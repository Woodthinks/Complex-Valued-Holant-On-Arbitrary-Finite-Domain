import Holant.ClassicalUniformCenterGuardedRPR
import Holant.ClassicalUniformCenterScalarFold
import Holant.ClassicalUniformCenterGuard

/-! The full-slot single block returns the scalar slot center once the
guarded matrix-unit contraction is identified with the slot guard. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem slotGuard_hermitian : (paired (space U) (space U))ᴴ = paired (space U) (space U) := by
  rw [paired_star,(space_positive U).isHermitian.eq]

omit [DecidableEq X] [Nonempty A] in
theorem slotGuard_idempotent (iso : Uᴴ * U = 1) :
    paired (space U) (space U) * paired (space U) (space U) = paired (space U) (space U) := by
  rw [paired_mul,projection iso]

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem slotGuard_positive : (paired (space U) (space U)).PosSemidef := by
  have eq : paired (space U) (space U) =
      paired (lift U) (lift U) * (paired (lift U) (lift U))ᴴ := by
    rw [paired_star,paired_mul]
    rfl
  rw [eq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
/-- A scaled projector whose slot compression is a scalar guard gives
both full-input Gram coefficients without choosing a Pauli packet. -/
theorem guarded_full_formulas_of_projection (_iso : Uᴴ * U = 1)
    (E : Op ((X × X) × (X × X))) {k w : ℂ}
    (hermitian : Eᴴ = E) (idempotent : E * E = E)
    (rearranged : rearrange (scalarSlotCenter U) = k • E)
    (compressed : paired (space U) (space U) * E * paired (space U) (space U) =
      w • paired (space U) (space U)) :
    guardedRearrange (space U) (scalarSlotCenter U) =
        (k * w) • paired (space U) (space U) ∧
      oneSidedGuardGram (space U) (scalarSlotCenter U) =
        ((k * star k) * w) • paired (space U) (space U) := by
  constructor
  · rw [guardedRearrange,rearranged,Matrix.mul_smul,Matrix.smul_mul,compressed,smul_smul]
  · have core : (k • E) * (k • E)ᴴ = (k * star k) • E := by
      rw [Matrix.conjTranspose_smul,hermitian,Matrix.smul_mul,Matrix.mul_smul,idempotent,smul_smul]
    rw [oneSidedGuardGram,rangeGram,slotGuard_hermitian U,rearranged,
      core,Matrix.mul_smul,Matrix.smul_mul,compressed,smul_smul]

omit [Nonempty A] in
theorem guarded_full_range (iso : Uᴴ * U = 1) {c : ℂ} (live : c ≠ 0)
    (formula : guardedRearrange (space U) (scalarSlotCenter U) =
      c • paired (space U) (space U)) :
    guardedRangeSupport (space U) (scalarSlotCenter U) = paired (space U) (space U) := by
  let G := paired (space U) (space U)
  have gp : G.PosSemidef := slotGuard_positive U
  have gi : G * G = G := slotGuard_idempotent U iso
  have gram : guardedRangeGram (space U) (scalarSlotCenter U) = (c * star c) • G := by
    rw [guardedRangeGram,formula,Matrix.conjTranspose_smul,gp.isHermitian.eq,
      Matrix.smul_mul,Matrix.mul_smul,gi,smul_smul]
  have scaled : ((c * star c) • G).PosSemidef := by
    rw [← gram]
    exact guardedRangeGram_positive _ _
  have support : SupportOf G G := ⟨gp.isHermitian.eq,gi,fun _ zero => zero⟩
  unfold guardedRangeSupport
  exact (History.power_eq _ _ gram 0).trans
    ((Pauli.powerAt_zero_smul gp (mul_ne_zero live (star_ne_zero.mpr live)) scaled).trans
      (support.eq_powerAt gp).symm)

theorem guarded_full_center (iso : Uᴴ * U = 1) {c : ℂ} (live : c ≠ 0)
    (formula : guardedRearrange (space U) (scalarSlotCenter U) =
      c • paired (space U) (space U)) :
    guardedCenter (space U) (scalarSlotCenter U) (scalarSlotCenter_positive U) = scalarSlotCenter U := by
  let G := paired (space U) (space U)
  let P := scalarSlotCenter U
  have gp : G.PosSemidef := slotGuard_positive U
  have pp : P.PosSemidef := scalarSlotCenter_positive U
  have pi : P * P = P := scalarSlotCenter_idempotent U iso
  have fixed : G * P * G = P := by
    unfold P scalarSlotCenter
    rw [Matrix.mul_smul,Matrix.smul_mul,paired_guard_outer
      (space_positive U).isHermitian.eq (space_positive U).isHermitian.eq (projection iso)]
  have second : guardedCenterGram (space U) P = P := by
    rw [guardedCenterGram,guarded_full_range U iso live formula,gp.isHermitian.eq,fixed]
  have support : SupportOf P P := ⟨pp.isHermitian.eq,pi,fun _ zero => zero⟩
  unfold guardedCenter
  exact (History.power_eq _ pp second 0).trans (support.eq_powerAt pp).symm

omit [Nonempty A] in
theorem guarded_full_supports_agree (iso : Uᴴ * U = 1) {c d : ℂ}
    (cLive : c ≠ 0) (dLive : d ≠ 0)
    (formula : guardedRearrange (space U) (scalarSlotCenter U) =
      c • paired (space U) (space U))
    (oneSided : oneSidedGuardGram (space U) (scalarSlotCenter U) =
      d • paired (space U) (space U)) :
    powerAt (oneSidedGuardGram_positive (space U) (scalarSlotCenter U)) 0 =
      guardedRangeSupport (space U) (scalarSlotCenter U) := by
  let G := paired (space U) (space U)
  have gp : G.PosSemidef := slotGuard_positive U
  have gi : G * G = G := slotGuard_idempotent U iso
  have scaled : (d • G).PosSemidef := by rw [← oneSided]; exact oneSidedGuardGram_positive _ _
  have support : SupportOf G G := ⟨gp.isHermitian.eq,gi,fun _ zero => zero⟩
  calc
    _ = powerAt scaled 0 := History.power_eq _ _ oneSided 0
    _ = powerAt gp 0 := Pauli.powerAt_zero_smul gp dLive scaled
    _ = G := (support.eq_powerAt gp).symm
    _ = _ := (guarded_full_range U iso cLive formula).symm

end Holant.Pauli.Slot.Hilbert
