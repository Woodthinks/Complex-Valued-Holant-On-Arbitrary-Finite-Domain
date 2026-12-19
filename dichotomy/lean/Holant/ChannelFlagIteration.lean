import Holant.ChannelFlagStep

/-!
# Iteration bound and termination over a finite field

The criterion consumes one ordinary LP solver. At a nonterminal tuple
it supplies a rational grading step. Any sequence of such steps has
polynomial length, and all terminal outputs have separating weights.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


open Oracle

variable [Fintype C] [Fintype W] [Fintype K] (s : LP.Solver)

include s in
theorem progress (f : Input K D I) :
    Terminal pin p f ∨ ∃ q t, Step pin p f q t := by
  let G := patch pin p f
  let : Fintype (Program.Column G) := inferInstance
  let : Fintype (Program.Place G) := inferInstance
  obtain ⟨z,t,hz,ht,h⟩ := Program.run (G := G) s
    (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _) (Fintype.equivFin _)
  by_cases he : Program.Rigid G
  · exact Or.inl (terminal pin p f he)
  right
  rw [h] at he
  push Not at he
  by_cases hn : ∃ a, Program.Witness G a
      (Poly.lift (Poly.decode (z a ∘ Fintype.equivFin (Poly.Columns (Program.Column G) (Program.Place G)))))
  · obtain ⟨a,ha⟩ := hn
    exact marked_step (Poly.solution s (hz a)).1 ha
  · obtain ⟨u,hu,hs⟩ := he (fun a e => hn ⟨a,e⟩)
    exact ⟨p,scalar_step (Poly.solution s ht).1 hu hs⟩

inductive Path : (C → D → D) → Input K D I → (C → D → D) → Input K D I → ℕ → Prop
  | done (p f) : Path p f p f 0
  | next {p f q t r u n} : Step pin p f q t → Path q t r u n → Path p f r u (n+1)

variable {pin p} {f u : Input K D I} {q : C → D → D} {n : ℕ}

omit [Fintype K] in
theorem Path.length (h : Path pin p f q u n) : n + bound q u ≤ bound p f := by
  induction h with
  | done => simp
  | next a _ ih =>
    have hl := a.decreases
    omega

omit [Fintype K] [Fintype W] in
theorem Path.grading (h : Path pin p f q u n) (hp : Graded pin p f) : Graded pin q u := by
  induction h with
  | done => exact hp
  | next h _ ih => exact ih (h.grading hp)

variable (pin p f)

include s in
theorem iterate : ∃ q u n, Path pin p f q u n ∧ Terminal pin q u := by
  suffices ∀ m p (f : Input K D I), bound p f ≤ m →
      ∃ q u n, Path pin p f q u n ∧ Terminal pin q u from
    this _ _ _ le_rfl
  intro m
  induction m with
  | zero =>
    intro p f h
    rcases progress pin p s f with t|⟨q,u,a⟩
    · exact ⟨p,f,0,.done p f,t⟩
    · exact False.elim (Nat.not_lt_zero _ (a.decreases.trans_le h))
  | succ m ih =>
    intro p f h
    rcases progress pin p s f with t|⟨q,u,a⟩
    · exact ⟨p,f,0,.done p f,t⟩
    · obtain ⟨r,b,n,hp,t⟩ := ih q u (Nat.le_of_lt_succ (a.decreases.trans_le h))
      exact ⟨r,b,n+1,.next a hp,t⟩

include s in
theorem finish (h : Graded pin p f) :
    ∃ q u n, Path pin p f q u n ∧
      n ≤ Fintype.card C * Fintype.card D ^ 2 * (Fintype.card (Cells D I) + 1) +
      Fintype.card (Cells D I) ∧ Graded pin q u ∧ Terminal pin q u := by
  obtain ⟨q,u,n,hp,ht⟩ := iterate pin p s f
  exact ⟨q,u,n,hp,(Nat.le_add_right n _).trans (hp.length.trans (bound_le p f)),hp.grading h,ht⟩


end Physical

end Holant.Channel.Filtration