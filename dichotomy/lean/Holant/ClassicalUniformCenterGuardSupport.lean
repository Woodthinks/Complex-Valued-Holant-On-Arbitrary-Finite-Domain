import Holant.ClassicalUniformCenterGuardedRPR

/-! A positive operator and its square have the same support. This
identifies the physically available one-sided Gram with the double
guarded Gram when the rearrangement is a projection. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Channel
open Matrix
open scoped Classical MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem powerAt_zero_square {M : Op X} (positive : M.PosSemidef)
    (squarePositive : (M * M).PosSemidef) :
    powerAt squarePositive 0 = powerAt positive 0 := by
  let S := powerAt positive 0
  have square : M * M = powerAt positive 2 := by
    calc
      M * M = powerAt positive 1 * powerAt positive 1 := by simp only [powerAt_one]
      _ = powerAt positive 2 := by rw [powerAt_mul]; norm_num
  have inverse : S = powerAt positive (-2) * (M * M) := by
    calc
      S = powerAt positive 0 := rfl
      _ = powerAt positive (-2) * powerAt positive 2 := by rw [powerAt_mul]; norm_num
      _ = powerAt positive (-2) * (M * M) := by rw [square]
  have support : SupportOf (M * M) S := {
    hermitian := (powerAt_pos positive 0).isHermitian.eq
    fixed := by
      change powerAt positive 0 * (M * M) = M * M
      rw [← Matrix.mul_assoc,(powerAt_support positive).fixed]
    kernel B zero := by
      rw [inverse,Matrix.mul_assoc,zero,Matrix.mul_zero] }
  exact (support.eq_powerAt squarePositive).symm

end Holant.Channel

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X]

theorem guard_supports_agree_of_projection
    (sector : Op (X × X)) (P : Op ((X × X) × (X × X)))
    (sectorHermitian : sectorᴴ = sector)
    (positive : (rearrange P).PosSemidef)
    (idempotent : rearrange P * rearrange P = rearrange P) :
    powerAt (oneSidedGuardGram_positive sector P) 0 = guardedRangeSupport sector P := by
  let G := paired sector sector
  let A := rearrange P
  let T := G * A * G
  have guardStar : Gᴴ = G := by unfold G; rw [paired_star,sectorHermitian]
  have tPositive : T.PosSemidef := by
    have h := positive.conjTranspose_mul_mul_same G
    simpa only [T,A,guardStar] using h
  have tStar : Tᴴ = T := tPositive.isHermitian.eq
  have first : oneSidedGuardGram sector P = T := by
    change Gᴴ * (A * Aᴴ) * G = T
    rw [guardStar,positive.isHermitian.eq,idempotent]
  have second : guardedRangeGram sector P = T * T := by
    change T * Tᴴ = T * T
    rw [tStar]
  have squarePositive : (T * T).PosSemidef := by
    rw [← second]
    exact guardedRangeGram_positive sector P
  have firstPower := History.power_eq (oneSidedGuardGram_positive sector P) tPositive first 0
  have secondPower := History.power_eq (guardedRangeGram_positive sector P) squarePositive second 0
  change powerAt (oneSidedGuardGram_positive sector P) 0 =
    powerAt (guardedRangeGram_positive sector P) 0
  rw [firstPower,secondPower,powerAt_zero_square tPositive squarePositive]

end Holant.Pauli.UniformCenter
