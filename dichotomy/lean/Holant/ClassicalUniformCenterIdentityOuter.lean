import Holant.ClassicalUniformCenterMatrixUnits
import Holant.ClassicalTerminalIdentitySlot

/-! The identity line of an isometric slot has an explicit rank-one
normalization, valid in every nonempty dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]

theorem identity_line_outer (U : Matrix X (A × B) ℂ) (isometry : Uᴴ * U = 1) :
    Route.line (pack (U * Uᴴ)) =
      (Fintype.card (A × B) : ℂ)⁻¹ • Channel.outer (U * Uᴴ) := by
  let Q : Op X := U * Uᴴ
  let v := pack Q
  let n : ℂ := Fintype.card (A × B)
  have live : n ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hermitian : Qᴴ = Q := by simp [Q,Matrix.conjTranspose_mul]
  have square : Q * Q = Q := by
    change (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ
    calc
      _ = U * (Uᴴ * U) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * Uᴴ := by rw [isometry,Matrix.mul_one]
  have norm : star v ⬝ᵥ v = n := by
    rw [pack_trace,hermitian,square]
    change trace (U * Uᴴ) = _
    rw [Matrix.trace_mul_comm,isometry,Matrix.trace_one]
  let P : Op (X × X) := n⁻¹ • Matrix.vecMulVec v (star v)
  have positive : P.PosSemidef := by
    apply (Matrix.posSemidef_vecMulVec_self_star v).smul
    exact inv_nonneg.mpr (by dsimp [n]; positivity)
  have outerSquare : Matrix.vecMulVec v (star v) * Matrix.vecMulVec v (star v) =
      n • Matrix.vecMulVec v (star v) := by
    rw [Matrix.vecMulVec_mul_vecMulVec,norm]
    ext i j
    simp [Matrix.vecMulVec_apply,mul_left_comm]
  have idem : P * P = P := by
    dsimp [P]
    rw [Matrix.smul_mul,Matrix.mul_smul,outerSquare,smul_smul,smul_smul]
    congr 1
    field_simp [live]
  have result := Route.line_of_scaled_projection v positive idem (inv_ne_zero live) rfl
  simpa [P,n,Q,v,Channel.outer] using result

end Holant.Pauli.Slot.Hilbert
