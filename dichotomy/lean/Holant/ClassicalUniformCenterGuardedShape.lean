import Holant.ClassicalUniformCenterGuardedRPR
import Holant.ClassicalSectorPowerScaling

/-! An explicit nonzero Gram coefficient transports both guarded RPR
support steps through one physical isometric embedding. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel History
open scoped Classical MatrixOrder ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  (E : Matrix ((X × X) × (X × X)) ((Y × Y) × (Y × Y)) ℂ)
  (sector : Op (X × X)) (physical : Op ((X × X) × (X × X)))
  (intrinsic : Op ((Y × Y) × (Y × Y)))

/-- Once the guarded rearranged Gram has the same embedded range,
the first support is exactly the embedded intrinsic support. -/
theorem guardedRangeSupport_expand (iso : Eᴴ * E = 1) {c : ℂ} (live : c ≠ 0)
    (gram : guardedRangeGram sector physical = c • expand E (rangeGram intrinsic)) :
    guardedRangeSupport sector physical = expand E (rangeSupport intrinsic) := by
  have basePositive : (expand E (rangeGram intrinsic)).PosSemidef := expand_pos E (rangeGram_positive intrinsic)
  have scaledPositive : (c • expand E (rangeGram intrinsic)).PosSemidef := by
    rw [← gram]
    exact guardedRangeGram_positive sector physical
  have same := History.power_eq (guardedRangeGram_positive sector physical) scaledPositive gram 0
  calc
    guardedRangeSupport sector physical = powerAt scaledPositive 0 := same
    _ = powerAt basePositive 0 := Pauli.powerAt_zero_smul basePositive live scaledPositive
    _ = expand E (rangeSupport intrinsic) :=
      powerAt_expand basePositive (rangeGram_positive intrinsic) iso rfl 0

theorem guardedCenter_expand (iso : Eᴴ * E = 1)
    (physicalPositive : physical.PosSemidef) (localPositive : intrinsic.PosSemidef)
    (input : physical = expand E intrinsic) {c : ℂ} (live : c ≠ 0)
    (gram : guardedRangeGram sector physical = c • expand E (rangeGram intrinsic)) :
    guardedCenter sector physical physicalPositive = expand E (center intrinsic localPositive) := by
  have support := guardedRangeSupport_expand E sector physical intrinsic iso live gram
  have second : guardedCenterGram sector physical = expand E (centerGram intrinsic) := by
    rw [guardedCenterGram,support,input,expand_star,expand_mul iso,expand_mul iso]
    rfl
  exact powerAt_expand (guardedCenterGram_positive sector physicalPositive)
    (centerGram_positive localPositive) iso second.symm 0

end Holant.Pauli.UniformCenter
