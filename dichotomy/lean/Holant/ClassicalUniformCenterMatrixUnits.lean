import Holant.ClassicalUniformCenterSlotEigen
import Holant.ClassicalIncidence

/-! Matrix-unit twirling gives the scalar identity without choosing a
projective Pauli packet. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A]

theorem matrix_unit_twirl (M : Op A) :
    (∑ p : A × A,Splitting.unit p * M * (Splitting.unit p)ᴴ) =
      trace M • (1 : Op A) := by
  ext x y
  simp [Splitting.unit,Fintype.sum_prod_type,Matrix.sum_apply,Matrix.single_apply,
    Matrix.trace,Matrix.one_apply,Matrix.smul_apply,
    smul_eq_mul,mul_ite,eq_comm]
  symm
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp [eq_comm]
  · intro i _ hi
    simp [Ne.symm hi]

variable {X B : Type} [Fintype X] [DecidableEq X]
  [Fintype B] [DecidableEq B]

omit [Fintype X] [DecidableEq X] in
/-- The physical slot projector is the sum of the embedded matrix-unit
lines with the common spectator normalization. -/
theorem space_matrix_units (U : Matrix X (A × B) ℂ) :
    space U = (factor B * factor B) •
      ∑ p : A × A,Channel.outer (Slot.action U (Splitting.unit p)) := by
  have entry (x : X × X) (p : A × A) :
      (lift U) x p = factor B * (pack (Slot.action U (Splitting.unit p))) x := by
    change factor B * (raw U) x p = _
    exact congrArg (fun z : ℂ => factor B * z) (congrFun (column U p) x)
  ext x y
  simp only [space,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,
    Matrix.sum_apply,Channel.outer,Matrix.vecMulVec_apply,Pi.star_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  rw [entry,entry,star_mul,real]
  ring

omit [DecidableEq X] in
/-- On an embedded slot, the reshuffled slot projector applies the
matrix-unit twirl, independently of a Pauli basis. -/
theorem network_space_on_slot (U : Matrix X (A × B) ℂ)
    (isometry : Uᴴ * U = 1) (M : Op A) :
    Channel.network (space U) *ᵥ pack (Slot.action U M) =
      (factor B * factor B) • pack (Slot.action U (trace M • (1 : Op A))) := by
  have action (p : A × A) :
      Channel.paired (Slot.action U (Splitting.unit p)) (Slot.action U (Splitting.unit p)) *ᵥ
          pack (Slot.action U M) =
        pack (Slot.action U (Splitting.unit p * M * (Splitting.unit p)ᴴ)) := by
    rw [Channel.paired_action,Slot.action_star,Slot.action_mul isometry,Slot.action_mul isometry]
  have sumAction :
      (∑ p : A × A,pack (Slot.action U (Splitting.unit p * M * (Splitting.unit p)ᴴ))) =
        pack (Slot.action U (trace M • (1 : Op A))) := by
    rw [← map_sum,← map_sum,matrix_unit_twirl]
  rw [space_matrix_units,network_smul,Matrix.smul_mulVec,network_sum,Matrix.sum_mulVec]
  simp_rw [network_outer,action]
  rw [sumAction]

end Holant.Pauli.Slot.Hilbert
