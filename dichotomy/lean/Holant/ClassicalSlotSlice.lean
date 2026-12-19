import Holant.ClassicalSlotPull

/-!
# The intrinsic slice map with two spectators

A right spectator is traced against the test matrix. A left
spectator remains an identity. Nonzero scalar normalization does
not affect the intrinsic range.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Center

variable {X Y A B C D : Type}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {U : Matrix X (A × C) ℂ} {V : Matrix Y (B × D) ℂ} {T : Op (A × B)}

omit [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq B] in
theorem padded_contract (T : Op (A × B)) (W : Op (B × D)) :
    contraction (padded C D T) W = contraction T (left W) ⊗ₖ (1 : Op C) := by
  ext ⟨a,c⟩ ⟨b,e⟩
  simp only [contraction,Matrix.of_apply,Fintype.sum_prod_type,padded_apply,Matrix.kronecker_apply,
    left,Matrix.one_apply,ite_mul,mul_ite,zero_mul,mul_zero,mul_one,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.mul_sum]
  by_cases h : c = e
  · simp only [h,ite_true]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
  simp [h]

omit [Fintype X] [DecidableEq A] [DecidableEq X] [DecidableEq Y] in
theorem padded_slices [Nonempty D] (U : Matrix X (A × C) ℂ)
    (hv : Vᴴ * V = 1) (ht : T.PosSemidef) :
    slices (expand (U ⊗ₖ V) (padded C D T)) = (slices T).map (action U) := by
  rw [lift_slices U hv (padded_positive ht)]
  apply le_antisymm
  · rintro _ ⟨_,⟨W,rfl⟩,rfl⟩
    refine ⟨_,slices_mem T (left W),?_⟩
    change action U (contraction T (left W)) = expand U (contraction _ W)
    rw [padded_contract,action_apply]
  rintro _ ⟨_,⟨W,rfl⟩,rfl⟩
  obtain ⟨d⟩ := ‹Nonempty D›
  let R : Op (B × D) := W ⊗ₖ Matrix.single d d 1
  have he : left R = W := by
    simp [R,left_tensor]
  refine ⟨_,slices_mem _ R,?_⟩
  change expand U (contraction _ R) = action U (contraction T W)
  rw [padded_contract,he,action_apply]

omit [Fintype X] [DecidableEq X] [DecidableEq Y] in
theorem scale_range (T : Op (X × Y)) {c : ℂ} (hc : c ≠ 0) :
    slices (c • T) = slices T := by
  apply le_antisymm
  · rintro _ ⟨D,rfl⟩
    change contraction _ _ ∈ _
    rw [contraction_smul]
    exact (slices T).smul_mem _ (slices_mem T D)
  rintro _ ⟨D,rfl⟩
  exact (slices (c • T)).smul_mem_iff hc |>.mp
    (show c • contraction T D ∈ _ from by rw [← contraction_smul]; exact slices_mem _ _)

end Slot

end Holant.Pauli

