import Holant.ClassicalToralLabels

/-!
# Further changes of frame respecting the physical marks

A unitary may be chosen independently within every position weight
space. This applies both to the registered calibration and to the
finite forms of pure paths.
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
  {p : Σ v, I v} {W : N.Profile p} (A : W.Diagonal r) (j : W.J)


def Admissible (F : ∀ i, Rot (W.L.T j i)) : Prop :=
  ∀ i x y, ((A.F j i).valᴴ * (F i).valᴴ) x y ≠ 0 → A.mark j i x = A.mark j i y

variable [DecidableEq D] (H : Physical S)

include H in
theorem adapt {F : ∀ i, Rot (W.L.T j i)} (h : A.Admissible j F)
    (x : N.Kept p) (a : Config (W.L.T j))
    (hu : Slot.Toral.view (N.rotated r.Q p) (W.L.V j) (fun i => (F i)⁻¹) x a ≠ 0) :
    ∀ z ∈ toral (N.returnSet p) (r.Q p), z x = z (A.label j a) := by
  let R := Slot.Toral.view (N.rotated r.Q p) (W.L.V j) (A.F j)
  let G := fun i => (A.F j i).valᴴ * (F i).valᴴ
  have l : Slot.Toral.view (N.rotated r.Q p) (W.L.V j) (fun i => (F i)⁻¹) = R * kron G := by
    unfold R Slot.Toral.view Slot.Toral.columns
    rw [Matrix.mul_assoc,Matrix.mul_assoc,kron_mul]
    have w : (fun i => (A.F j i).val * G i) = fun i => (F i).valᴴ := by
      funext i
      dsimp only [G]
      rw [← Matrix.mul_assoc,rot_right,Matrix.one_mul]
    rw [w]
    rfl
  rw [l,Matrix.mul_apply] at hu
  obtain ⟨b,_,q⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hg (i : W.L.I) : G i (b i) (a i) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul q :
      (∏ i, G i (b i) (a i)) ≠ 0)) i (Finset.mem_univ _)
  intro z hz
  exact ((A.fit j).reads x b (left_ne_zero_of_mul q) _ hz).trans
    (A.total j H (fun i => h i _ _ (hg i)) hz)

end Sites.Profile.Diagonal

end Holant.Pauli

