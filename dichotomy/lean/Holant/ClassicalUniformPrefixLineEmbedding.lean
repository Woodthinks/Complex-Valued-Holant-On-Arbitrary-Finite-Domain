import Holant.ClassicalUniformCenterScalarCopy

/-! Intrinsic identity lines embed into the identity line of the actual
physical slot, including any spectator. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem line_smul (v : X → ℂ) {c : ℂ} (live : c ≠ 0) : line (c • v) = line v := by
  have gram : Matrix.vecMulVec (c • v) (star (c • v)) =
      (c * star c) • Matrix.vecMulVec v (star v) := by
    ext x y
    simp [Matrix.vecMulVec_apply,Pi.smul_apply,Pi.star_apply]
    ring
  have scaled : ((c * star c) • Matrix.vecMulVec v (star v)).PosSemidef := by
    rw [← gram]
    exact Matrix.posSemidef_vecMulVec_self_star _
  unfold line
  exact (History.power_eq _ _ gram 0).trans
    (Pauli.powerAt_zero_smul (Matrix.posSemidef_vecMulVec_self_star _)
      (mul_ne_zero live (star_ne_zero.mpr live)) scaled)

theorem line_isometry (L : Matrix X Y ℂ) (iso : Lᴴ * L = 1) (v : Y → ℂ) :
    expand L (line v) = line (L *ᵥ v) := by
  have gram : expand L (Matrix.vecMulVec v (star v)) =
      Matrix.vecMulVec (L *ᵥ v) (star (L *ᵥ v)) := by
    rw [Channel.expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  unfold line
  exact (powerAt_expand (Matrix.posSemidef_vecMulVec_self_star _)
    (Matrix.posSemidef_vecMulVec_self_star _) iso gram 0).symm

end Holant.Pauli.Route

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

omit [Nonempty A] in
theorem intrinsic_identityLine (iso : Uᴴ * U = 1) :
    expand (lift U) (Route.line (flatten (1 : Op A))) = identityLine U := by
  rw [Route.line_isometry (lift U) (Slot.Hilbert.iso iso)]
  have value : lift U *ᵥ flatten (1 : Op A) = (factor B) • pack (U * Uᴴ) := by
    change lift U *ᵥ pack (1 : Op A) = _
    rw [lift,Matrix.smul_mulVec,applied,Slot.action_one]
  rw [value,Route.line_smul _ (pos (B := B)).ne']
  rfl

end Holant.Pauli.Slot.Hilbert
