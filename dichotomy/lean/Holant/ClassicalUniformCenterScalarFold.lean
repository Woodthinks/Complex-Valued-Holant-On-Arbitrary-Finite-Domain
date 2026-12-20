import Holant.ClassicalUniformCenterProductCorner
import Holant.ClassicalLiftBlock

/-! Scalar centers have their own fusion law in every finite slot;
no projective basis is needed to initialize or retain a scalar branch. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter History
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

def scalarSlotCenter : Op ((X × X) × (X × X)) :=
  (Fintype.card (A × A) : ℂ)⁻¹ • outer (space U)

omit [DecidableEq X] [Nonempty A] in
theorem space_trace (isometry : Uᴴ * U = 1) :
    trace (space U) = (Fintype.card (A × A) : ℂ) := by
  rw [space,Matrix.trace_mul_comm,iso isometry,Matrix.trace_one]

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem scalarSlotCenter_positive : (scalarSlotCenter U).PosSemidef := by
  apply (Matrix.posSemidef_vecMulVec_self_star (pack (space U))).smul
  exact inv_nonneg.mpr (Nat.cast_nonneg _)

omit [DecidableEq X] in
theorem scalarSlotCenter_idempotent (isometry : Uᴴ * U = 1) :
    scalarSlotCenter U * scalarSlotCenter U = scalarSlotCenter U := by
  let n : ℂ := Fintype.card (A × A)
  have live : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have square : outer (space U) * outer (space U) = n • outer (space U) := by
    rw [Channel.outer,Matrix.vecMulVec_mul_vecMulVec,Channel.pack_trace,
      (space_positive U).isHermitian.eq,projection isometry,space_trace U isometry]
    ext i j
    simp [n,Matrix.vecMulVec_apply,mul_left_comm]
  unfold scalarSlotCenter
  change (n⁻¹ • outer (space U)) * (n⁻¹ • outer (space U)) = n⁻¹ • outer (space U)
  rw [Matrix.smul_mul,Matrix.mul_smul,square,smul_smul,smul_smul]
  congr 1
  field_simp [live]

theorem scalarSlotCenter_product (isometry : Uᴴ * U = 1) :
    productRange (scalarSlotCenter U) (scalarSlotCenter U) = scalarSlotCenter U := by
  exact productRange_corner_self (space U) (Fintype.card (A × A) : ℂ)⁻¹
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
    (projection isometry) (scalarSlotCenter_positive U) (scalarSlotCenter_idempotent U isometry)

end Holant.Pauli.Slot.Hilbert
