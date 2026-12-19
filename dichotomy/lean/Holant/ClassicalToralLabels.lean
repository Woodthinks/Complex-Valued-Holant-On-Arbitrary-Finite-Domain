import Holant.ClassicalToralDual
import Holant.ClassicalToralAxis

/-!
# Finite physical marks for the toral images

A position is marked by the total weight at a fixed spectator word.
Equality of marks is exactly agreement of all traceless one-position
restrictions. This description is independent of spectator spins.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli
namespace Sites.Profile.Diagonal

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v} {W : N.Profile p} (A : W.Diagonal r) (j : W.J) (i : W.L.I)

def mark (x : W.L.T j i) : D :=
  r.a p (A.label j (Function.update (Classical.arbitrary (Config (W.L.T j))) i x))

theorem mark_iff (x y : W.L.T j i) :
    A.mark j i x = A.mark j i y ↔
    ∀ z ∈ toral (N.returnSet p) (r.Q p),
      Slot.Toral.axis (A.label j) i z x = Slot.Toral.axis (A.label j) i z y := by
  unfold mark
  rw [r.names.names p]
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  rw [← sub_eq_zero,← sub_eq_zero (a := Slot.Toral.axis _ _ _ _),
    Slot.Toral.axis_diff]
  rfl

variable [DecidableEq D] (H : Physical S)

include H in
theorem trivial_axis (h : W.Marked j i) {z : N.Kept p → ℝ}
    (hz : z ∈ toral (N.returnSet p) (r.Q p)) :
    Slot.Toral.axis (A.label j) i z = 0 := by
  have g (x y : W.L.T j i) :
      Slot.Toral.axis (A.label j) i z x = Slot.Toral.axis (A.label j) i z y := by
    rw [← sub_eq_zero,Slot.Toral.axis_diff,sub_eq_zero]
    exact Sites.Toral.mark_constant H (A.fit j) hz _ _ (by
      intro k hk
      rw [Function.update_of_ne (show k ≠ i from fun e => hk (e.symm ▸ h)),
        Function.update_of_ne (show k ≠ i from fun e => hk (e.symm ▸ h))])
  funext x
  have e := Slot.Toral.axis_sum (A.label j) i z
  rw [Finset.sum_congr (s₂ := Finset.univ) rfl (fun y _ => g y x),
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Fintype.card_ne_zero (α := W.L.T j i))

include H in
theorem constant_mark (h : W.Marked j i) (x y : W.L.T j i) : A.mark j i x = A.mark j i y :=
  (A.mark_iff _ _ _ _).mpr fun _ hz => by rw [A.trivial_axis j i H h hz]; rfl

include H in
theorem decompose {z : N.Kept p → ℝ}
    (hz : z ∈ toral (N.returnSet p) (r.Q p)) :
    ∃ b, ∀ a, z (A.label j a) = b + ∑ i, Slot.Toral.axis (A.label j) i z (a i) := by
  obtain ⟨_,_,g⟩ := (A.fit j).additive (r.products W j H)
    (W.L.iso j) (r.occupied W j) hz
  exact Slot.Toral.coordinates g

include H in
theorem total {x y : Config (W.L.T j)}
    (hm : ∀ i, A.mark j i (x i) = A.mark j i (y i))
    {z : N.Kept p → ℝ} (hz : z ∈ toral (N.returnSet p) (r.Q p)) :
    z (A.label j x) = z (A.label j y) := by
  obtain ⟨_,e⟩ := A.decompose j H hz
  rw [e,e]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => (A.mark_iff _ _ _ _).mp (hm i) z hz)

end Sites.Profile.Diagonal

end Holant.Pauli

