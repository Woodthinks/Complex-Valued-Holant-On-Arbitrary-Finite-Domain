import Holant.ClassicalRetry

/-!
# Implicit conjunction without an operation table

For constraints of occurrence width at most d+1, solve d constructs a
completion oracle on the conjunction. The input consists only of lists
of values, direct membership tests and completion routines. Each stage
of width descent and each restart is a terminating finite program.
-/

set_option autoImplicit false

namespace Holant.ClassicalSum

open Transitions

namespace Learning

variable {ι ε : Type} {D : ι → Type} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {n d : ℕ} {lower : Solver}

def increase (lower : Solver) : Solver := by
  intro ι ε D _ _ _ _ L n Q
  let combined := solveStages lower (L.copies (n+1)) (independent Q) (joins L n)
  exact {
    test := tests Q
    ask p := (combined.ask (samePins (n+1) p)).bind fun q =>
      .ok (q.map (fun x => read x 0))
  }

theorem increase_correct (h : Solves (d+1) lower) : Solves (d+2) (increase lower) := by
  intro ι ε D _ _ _ _ L n Q B R m hq hs hn
  have hc := solveStages_correct (L.copies (n+1)) h (independent_correct hq)
    (bundle_stable hs) (bundle_width hn) (joins_good m L n)
  refine ⟨tests_correct hq,fun p => ?_⟩
  apply (hc.ask (samePins (n+1) p)).bind
  intro q he
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨ha,hb⟩ := he.sound _ hx
    exact ⟨((joins_iff L R x).mp ha).1,fun i => hb (0,i)⟩
  · rintro ⟨y,hy,hp⟩
    have hh : copiesOf (n+1) y ∈ joined (bundle R) (joins L n) :=
      (joins_iff L R _).mpr ⟨hy,rfl⟩
    obtain ⟨x,hx⟩ := he.complete ⟨_,hh,fun t => hp t.2⟩
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨x,hx,rfl⟩⟩

/-- The recursion parameter counts the strict width decreases available.
Parameter zero handles relations with at most one row. -/
def solve : ℕ → Solver
  | 0 => base
  | d+1 => increase (solve d)

theorem solve_correct (d : ℕ) : Solves (d+1) (solve d) := by
  induction d with
  | zero => exact base_correct
  | succ d ih => exact increase_correct ih

def raw (test : Row D → Bool) (search : Search D) : Oracle Empty D :=
  ⟨test,fun p => .ok (search p)⟩

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem raw_correct {S : Set (Row D)} {test : Row D → Bool} {search : Search D}
    (ht : Decides S test) (hq : Searches S search) :
    Correct (fun _ : Empty => False) S (raw test search) :=
  ⟨ht,fun p => ⟨hq.sound p,fun ⟨x,hx⟩ => hq.complete p x hx⟩⟩

def extract (Q : Oracle Empty D) : Search D := fun p =>
  match Q.ask p with
  | .ok x => x
  | .error e => Empty.elim e

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)] in
theorem extract_correct {S : Set (Row D)} {Q : Oracle Empty D}
    (h : Correct (fun _ : Empty => False) S Q) : Searches S (extract Q) := by
  have hh (p) : Seed (restrictTo S p) (extract Q p) := by
    have hp := h.ask p
    unfold extract
    cases he : Q.ask p with
    | ok y => rw [he] at hp; exact hp
    | error e => exact Empty.elim e
  exact ⟨fun p => (hh p).sound,fun p x hx => (hh p).complete ⟨x,hx⟩⟩

def conjunction (d : ℕ) (L : Catalog D)
    (test : Fin (n+1) → Row D → Bool) (qs : Fin (n+1) → Search D) : Search D :=
  extract (solve d L (fun i => raw (test i) (qs i)))

/-- Mal'tsev operations are hidden. Rows, tests and pinning queries may use
different coordinate sorts. -/
theorem conjunction_correct (d : ℕ) (L : Catalog D)
    {test : Fin (n+1) → Row D → Bool} {qs : Fin (n+1) → Search D}
    {R : Fin (n+1) → Set (Row D)} {m : Malcev D}
    (ht : ∀ i, Decides (R i) (test i)) (hq : ∀ i, Searches (R i) (qs i))
    (hs : ∀ i, Stable m (R i)) (hn : ∀ i, Narrow (R i) (d+1)) :
    Searches (allOf R) (conjunction d L test qs) :=
  extract_correct (solve_correct d L _ _ R m
    (fun i => raw_correct (ht i) (hq i)) hs hn)

end Learning

end Holant.ClassicalSum

