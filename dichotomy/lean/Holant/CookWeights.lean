import Holant.CookSynchronize

/-! Access to dimension-weighted sums through a single synchronized circuit. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire.Fibre
open Oracle
open scoped Classical

variable {I Y X : Type} {B : I → Type}
variable [Fintype I] [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)]
variable {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {R : Presentation ℂ}
variable (V : ∀ l, Gate (B l))

def weight (G : TwoWire Bool) :=
  ∑ l, (Fintype.card (B l) : ℂ) * G.value (withId (V l))

theorem empty (G : TwoWire Bool) (e : G.n = 0) :
    weight V G = ((∑ l, Fintype.card (B l) : ℕ) : ℂ) := by
  have : IsEmpty (Fin G.n) := by rw [e]; exact inferInstance
  simp [weight,TwoWire.value]

theorem weighted {G : X → TwoWire Bool} (h : Available ε ok enc G)
    (s : Solver ε ok R (gate V)) :
    Exact ε ok enc R.basis R.map (fun x => weight V (G x)) := by
  have p : Directed.Solver ε ok R (fun b => paired (gate V b)) := s.paired
  have q : Directed.Solver ε ok R (checked V) := p.substitute guard
  have v := q _ (available h)
  apply (h.order.zero.exactValue (Exact.nat _ _ _ (∑ l, Fintype.card (B l))) v).cong
  intro x
  split
  · exact (empty V _ (by assumption)).symm
  · exact synchronized _ V (Nat.pos_of_ne_zero (by assumption))

variable [Fintype Y] (i : ∀ l, Matrix Y (B l) ℂ) (j : ∀ l, Matrix (B l) Y ℂ)

def combined (b : Bool) : Gate Y := ∑ l, embed (i l) (j l) (withId (V l) b)

theorem directSolver (ji : ∀ l, j l * i l = 1) (orth : ∀ l m, l ≠ m → j l * i m = 0)
    (s : Solver ε ok R (combined V i j)) : Solver ε ok R (gate V) := by
  have e : (fun b => embed (into i) (out j) (gate V b)) = combined V i j :=
    funext fun b => embed_direct (fun l => withId (V l) b) i j
  have u : Solver ε ok R (fun b => embed (into i) (out j) (gate V b)) := e.symm ▸ s
  intro Q code G h
  exact u.retract (retract i j ji orth) G h

end Holant.Cook.TwoWire.Fibre
