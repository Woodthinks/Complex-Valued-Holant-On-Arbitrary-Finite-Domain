import Holant.ClassicalUniformCenterMatrixUnits
import Holant.ClassicalUniformCenterGuardedFull

/-! Matrix-unit expansion of the complete slot projector and its
guarded rearrangement, without a choice of projective Pauli basis. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical Kronecker MatrixOrder ComplexOrder

private theorem pack_value {Z : Type} (M : Op Z) (p : Z × Z) :
    pack M p = M p.1 p.2 := rfl

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]

omit [Fintype X] [DecidableEq X] in
theorem rearrange_outer_sum (F : I → Op X) :
    rearrange (outer (∑ i,outer (F i))) =
      ∑ i,∑ j,outer (paired (F i) (F j)) := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  simp only [rearrange,Channel.outer,Channel.paired,pack_value,Matrix.vecMulVec_apply,
    Matrix.kronecker_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply,
    Matrix.sum_apply,Pi.star_apply,star_sum,star_mul,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype X] [DecidableEq X] in
theorem rearrange_outer_eq_weave_paired (M : Op (X × X)) :
    rearrange (outer M) = (paired M M).submatrix centerWeave centerWeave := by
  ext ⟨⟨a,e⟩,⟨b,f⟩⟩ ⟨⟨c,g⟩,⟨d,h⟩⟩
  simp [rearrange,Channel.outer,Channel.paired,pack_value,centerWeave,
    Matrix.vecMulVec_apply,Matrix.transpose_apply,
    Matrix.conjTranspose_apply,Pi.star_apply]

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem intertwine_two_actions (iso : Uᴴ * U = 1) (M N : Op A) :
    paired (Slot.action U M) (Slot.action U N) * lift U =
      lift U * paired M N := by
  have rawEq : paired (Slot.action U M) (Slot.action U N) * raw U =
      raw U * paired M N := by
    apply Matrix.mulVec_injective
    funext v
    obtain ⟨Z,rfl⟩ := pack.surjective v
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,applied,paired_action,paired_action,
      applied,Slot.action_star,Slot.action_mul iso,Slot.action_mul iso]
  rw [lift,Matrix.mul_smul,Matrix.smul_mul,rawEq]

omit [Fintype X] [DecidableEq X] in
theorem paired_scaled (c : ℂ) (M N : Op X) :
    paired (c • M) (c • N) = (c * star c) • paired M N := by
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [paired,Matrix.transpose_apply,Matrix.conjTranspose_apply,
    Matrix.smul_apply]
  ring

omit [DecidableEq X] [Nonempty A] in
theorem compressed_unit_pair (iso : Uᴴ * U = 1) (p q : A × A) :
    (lift U)ᴴ * paired ((factor B) • Slot.action U (Splitting.unit p))
        ((factor B) • Slot.action U (Splitting.unit q)) * lift U =
      (factor B * factor B) • paired (Splitting.unit p) (Splitting.unit q) := by
  rw [paired_scaled,real,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
    intertwine_two_actions U iso,← Matrix.mul_assoc,Slot.Hilbert.iso iso,Matrix.one_mul]

omit [Nonempty A] in
theorem matrix_unit_pair_outer_sum :
    (∑ p : A × A,∑ q : A × A,outer (paired (Splitting.unit p) (Splitting.unit q))) =
      (1 : Op ((A × A) × (A × A))) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  rw [Matrix.sum_apply,Finset.sum_eq_single (a,c)]
  · rw [Matrix.sum_apply,Finset.sum_eq_single (b,d)]
    · simp [Channel.outer,Channel.paired,pack_value,Matrix.vecMulVec_apply,
        Matrix.one_apply,Splitting.unit,Prod.mk.injEq,Pi.star_apply,Matrix.single_apply,
        mul_ite,and_assoc,eq_comm]
      split_ifs <;> simp_all
    · rintro ⟨i,j⟩ _ diff
      have ne : ¬(i = b ∧ j = d) := fun h => diff (Prod.ext h.1 h.2)
      simp [Channel.outer,Channel.paired,pack_value,Matrix.vecMulVec_apply,Splitting.unit,Matrix.single_apply,ne]
    · simp
  · rintro ⟨i,j⟩ _ diff
    have ne : ¬(i = a ∧ j = c) := fun h => diff (Prod.ext h.1 h.2)
    rw [Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro p _
    simp [Channel.outer,Channel.paired,pack_value,Matrix.vecMulVec_apply,Splitting.unit,Matrix.single_apply,ne]
  · simp

omit [DecidableEq X] [Fintype A] [DecidableEq A] [Nonempty A] in
theorem pull_outer_pair (L : Matrix (X × X) (A × A) ℂ) (M : Op (X × X)) :
    expand (paired L L)ᴴ (outer M) = outer (expand Lᴴ M) := by
  rw [Channel.expand,Channel.outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec,paired_star,paired_expand]
  rfl

omit [DecidableEq X] [Nonempty A] in
theorem compress_action_pair (iso : Uᴴ * U = 1) (M N : Op A) :
    expand (lift U)ᴴ (paired (Slot.action U M) (Slot.action U N)) = paired M N := by
  rw [Channel.expand,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    intertwine_two_actions U iso,← Matrix.mul_assoc,Slot.Hilbert.iso iso,Matrix.one_mul]

omit [DecidableEq X] [Nonempty A] in
/-- Four matrix-unit contractions give the exact spectator coefficient. -/
theorem full_slot_rearrange_compressed (iso : Uᴴ * U = 1) :
    let K := paired (lift U) (lift U)
    Kᴴ * rearrange (outer (space U)) * K = (factor B ^ 4) • 1 := by
  dsimp only
  let K := paired (lift U) (lift U)
  have start : Kᴴ * rearrange (outer (space U)) * K =
      expand Kᴴ (rearrange (outer (space U))) := by
    simp [Channel.expand]
  unfold K at start
  rw [start,space_matrix_units U,outer_smul,rearrange_smul,rearrange_outer_sum,
    expand_scalar,expand_sum]
  simp only [expand_sum,pull_outer_pair,compress_action_pair U iso,matrix_unit_pair_outer_sum]
  have eq : (factor B * factor B) * star (factor B * factor B) = factor B ^ 4 := by
    rw [star_mul,real]
    ring
  rw [eq]

omit [Fintype X] [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem slotGuard_eq_lift_pair :
    paired (space U) (space U) = paired (lift U) (lift U) * (paired (lift U) (lift U))ᴴ := by
  rw [paired_star,paired_mul]
  rfl

omit [Nonempty A] [DecidableEq X] in
theorem full_slot_rearrange_projection (iso : Uᴴ * U = 1) :
    (rearrange (outer (space U))).PosSemidef ∧
      rearrange (outer (space U)) * rearrange (outer (space U)) = rearrange (outer (space U)) := by
  rw [rearrange_outer_eq_weave_paired]
  constructor
  · exact (slotGuard_positive U).submatrix centerWeave
  · rw [Matrix.submatrix_mul_equiv,slotGuard_idempotent U iso]

omit [DecidableEq X] [Nonempty A] in
theorem full_slot_rearrange_guard (iso : Uᴴ * U = 1) :
    paired (space U) (space U) * rearrange (outer (space U)) * paired (space U) (space U) =
      (factor B ^ 4) • paired (space U) (space U) := by
  let K := paired (lift U) (lift U)
  have guard : paired (space U) (space U) = K * Kᴴ := slotGuard_eq_lift_pair U
  calc
    _ = K * (Kᴴ * rearrange (outer (space U)) * K) * Kᴴ := by
      rw [guard]
      simp only [Matrix.mul_assoc]
    _ = (factor B ^ 4) • paired (space U) (space U) := by
      rw [full_slot_rearrange_compressed U iso]
      simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,← guard]

omit [DecidableEq X] [Nonempty A] in
theorem guarded_full_explicit_formulas (iso : Uᴴ * U = 1) :
    guardedRearrange (space U) (scalarSlotCenter U) =
        ((Fintype.card (A × A) : ℂ)⁻¹ * factor B ^ 4) • paired (space U) (space U) ∧
      oneSidedGuardGram (space U) (scalarSlotCenter U) =
        (((Fintype.card (A × A) : ℂ)⁻¹ * star ((Fintype.card (A × A) : ℂ)⁻¹)) *
          factor B ^ 4) • paired (space U) (space U) := by
  apply guarded_full_formulas_of_projection U iso (rearrange (outer (space U)))
    (full_slot_rearrange_projection U iso).1.isHermitian.eq
    (full_slot_rearrange_projection U iso).2
  · simp [scalarSlotCenter,rearrange_smul]
  · exact full_slot_rearrange_guard U iso

theorem guarded_full_center_explicit (iso : Uᴴ * U = 1) :
    guardedCenter (space U) (scalarSlotCenter U) (scalarSlotCenter_positive U) = scalarSlotCenter U := by
  apply guarded_full_center U iso (c := (Fintype.card (A × A) : ℂ)⁻¹ * factor B ^ 4)
    (mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')) (pow_ne_zero 4 (pos (B := B)).ne'))
  exact (guarded_full_explicit_formulas U iso).1

theorem guarded_full_supports_explicit (iso : Uᴴ * U = 1) :
    powerAt (oneSidedGuardGram_positive (space U) (scalarSlotCenter U)) 0 =
      guardedRangeSupport (space U) (scalarSlotCenter U) := by
  let k : ℂ := (Fintype.card (A × A) : ℂ)⁻¹
  have kLive : k ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  have wLive : factor B ^ 4 ≠ 0 := pow_ne_zero _ pos.ne'
  exact guarded_full_supports_agree U iso (mul_ne_zero kLive wLive)
    (mul_ne_zero (mul_ne_zero kLive (star_ne_zero.mpr kLive)) wLive)
    (guarded_full_explicit_formulas U iso).1 (guarded_full_explicit_formulas U iso).2

end Holant.Pauli.Slot.Hilbert
