import Holant.ClassicalUniformCenterMatrixUnits
import Holant.ClassicalUniformCenterIdentityOuter
import Holant.ResidueRegisteredNormalizer

/-! The compressed realignment of an arbitrary isometric slot is its
identity line. This uses matrix units and does not choose a packet. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  (U : Matrix X (A × B) ℂ)

omit [DecidableEq X] [Nonempty A] in
theorem space_raw_fixed (isometry : Uᴴ * U = 1) : space U * raw U = raw U := by
  have h : space U * lift U = lift U := by
    rw [space,Matrix.mul_assoc,iso isometry,Matrix.mul_one]
  rw [lift,Matrix.mul_smul] at h
  ext x y
  have atEntry := congrFun (congrFun h x) y
  simp only [Matrix.smul_apply,smul_eq_mul] at atEntry
  exact mul_left_cancel₀ (pos (B := B)).ne' atEntry

omit [DecidableEq X] [Nonempty A] in
theorem space_action_fixed (isometry : Uᴴ * U = 1) (M : Op A) :
    space U *ᵥ pack (Slot.action U M) = pack (Slot.action U M) := by
  rw [← applied U M,Matrix.mulVec_mulVec,space_raw_fixed U isometry]

omit [Nonempty A] in
theorem trace_matrix_units_sum :
    (∑ p : A × A,trace (Splitting.unit p) • Splitting.unit p) = (1 : Op A) := by
  ext x y
  rw [Matrix.sum_apply,Finset.sum_eq_single (x,y)]
  · by_cases eq : x = y
    · subst y
      simp [Splitting.unit,Matrix.trace]
    · simp [Splitting.unit,Matrix.trace,eq]
  · rintro ⟨i,j⟩ _ diff
    simp [Splitting.unit,show ¬(i = x ∧ j = y) from
      fun h => diff (Prod.ext h.1 h.2)]
  · simp

omit [Fintype X] [DecidableEq X] [Nonempty B] in
omit [Nonempty A] in
theorem trace_action_units_sum :
    (∑ p : A × A,trace (Splitting.unit p) • pack (Slot.action U (Splitting.unit p))) =
      pack (U * Uᴴ) := by
  simp_rw [← map_smul]
  rw [← map_sum,← map_sum,trace_matrix_units_sum,Slot.action_one]

omit [Nonempty A] in
/-- Exact compressed matrix, with the spectator factor retained. -/
theorem compressed_network_matrix_units (isometry : Uᴴ * U = 1) :
    space U * Channel.network (space U) * space U =
      (factor B ^ 4) • Channel.outer (U * Uᴴ) := by
  let E := U * Uᴴ
  let coeff := factor B * factor B
  have each (p : A × A) :
      space U * Channel.network (space U) * Channel.outer (Slot.action U (Splitting.unit p)) =
        coeff • Matrix.vecMulVec
          (trace (Splitting.unit p) • pack E) (star (pack (Slot.action U (Splitting.unit p)))) := by
    rw [Channel.outer,Matrix.mul_vecMulVec,← Matrix.mulVec_mulVec,
      network_space_on_slot U isometry,Matrix.mulVec_smul,space_action_fixed U isometry]
    simp [coeff,E,Slot.action_one,map_smul,smul_smul]
  calc
    _ = coeff • ∑ p : A × A,
        space U * Channel.network (space U) * Channel.outer (Slot.action U (Splitting.unit p)) := by
      conv_lhs => enter [2]; rw [space_matrix_units U]
      simp [coeff,Matrix.mul_sum]
    _ = (coeff * coeff) • Matrix.vecMulVec (pack E) (star (pack E)) := by
      simp_rw [each,← Finset.smul_sum,smul_smul]
      congr 1
      ext a b
      have realTrace (p : A × A) : star (trace (Splitting.unit p)) = trace (Splitting.unit p) := by
        simp [Splitting.unit,Matrix.trace,Matrix.single_apply]
      have h := congrArg star (congrFun (trace_action_units_sum U) b)
      simp only [Finset.sum_apply,star_sum,Pi.smul_apply,smul_eq_mul,star_mul,realTrace] at h
      simp only [Matrix.sum_apply,Matrix.vecMulVec_apply,Pi.star_apply,Pi.smul_apply,smul_eq_mul]
      unfold E
      rw [← h,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by simp [coeff,E,Channel.outer,pow_succ]; ring

theorem compressed_network_identity_line (isometry : Uᴴ * U = 1) :
    space U * Channel.network (space U) * space U =
      ((Fintype.card A : ℂ) * (Fintype.card B : ℂ)⁻¹) •
        Route.line (pack (U * Uᴴ)) := by
  rw [compressed_network_matrix_units U isometry,identity_line_outer U isometry,smul_smul]
  have ha : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hb : (Fintype.card B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have factorEq := factor_square_eq_inv_card (B := B)
  congr 1
  rw [show factor B ^ 4 = (factor B * factor B) ^ 2 by ring,factorEq]
  simp only [Fintype.card_prod,Nat.cast_mul]
  field_simp [ha,hb]

end Holant.Pauli.Slot.Hilbert
