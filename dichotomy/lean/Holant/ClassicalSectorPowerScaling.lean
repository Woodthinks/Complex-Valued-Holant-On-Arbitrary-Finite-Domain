import Holant.ClassicalJoint

/-! A nonzero scalar on a positive physical gate does not change its
support projection. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
open Matrix Channel
open scoped MatrixOrder ComplexOrder

variable {X : Type} [Fintype X] [DecidableEq X] {M : Op X} {c : ℂ}

theorem powerAt_zero_smul (positive : M.PosSemidef) (nonzero : c ≠ 0)
    (scaled : (c • M).PosSemidef) : powerAt scaled 0 = powerAt positive 0 := by
  have support : SupportOf (c • M) (powerAt positive 0) :=
    Center.scale_support (powerAt_support positive) nonzero
  exact (support.eq_powerAt scaled).symm

omit [DecidableEq X] in
/-- Trace normalization erases a nonzero scalar before the common
branchwise filter is applied. -/
theorem trace_normalize_smul (M : Op X) (nonzero : c ≠ 0) :
    (Matrix.trace (c • M))⁻¹ • (c • M) = (Matrix.trace M)⁻¹ • M := by
  rw [Matrix.trace_smul,smul_eq_mul,smul_smul,_root_.mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ nonzero,mul_one]

end Holant.Pauli
