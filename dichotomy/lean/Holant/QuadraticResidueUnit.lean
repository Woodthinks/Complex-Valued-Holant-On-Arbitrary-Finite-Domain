import Holant.QuadraticNorm
import Holant.DescentPlace

/-! The nonzero registered Gaussian factors are units away from the
group orders, even when the phase coefficients are complex. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Quadratic.Phase
open Finset

variable {G k : Type} [AddCommGroup G] [Fintype G] [Field k]
  (Q : Phase G ℂ) (v : Descent.Place k)

theorem pair_unit_at (x y : G) : v.A.valuation (Q.pair x y) = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le
    (show Fintype.card G ≠ 0 from Fintype.card_pos.ne')).mp
  rw [← map_pow, ← Q.pair_nsmul, card_nsmul_eq_zero, Q.pair_zero, map_one]

theorem value_unit_at (x : G) : v.A.valuation (Q.val x) = 1 := by
  have ht (n : ℕ) : v.A.valuation (Q.val (n • x)) = v.A.valuation (Q.val x) ^ n := by
    induction n with
    | zero => rw [zero_smul, Q.zero, map_one, pow_zero]
    | succ n ih =>
      rw [succ_nsmul, Q.shift, map_mul, map_mul, Q.pair_unit_at v, mul_one, ih, pow_succ]
  apply (pow_eq_one_iff_of_nonneg zero_le
    (show Fintype.card G ≠ 0 from Fintype.card_pos.ne')).mp
  rw [← ht, card_nsmul_eq_zero, Q.zero, map_one]

theorem gauss_unit_at (hG : (Fintype.card G : k) ≠ 0) (h : Q.gauss ≠ 0) :
    v.A.valuation Q.gauss = 1 := by
  let a (x : G) : v.A :=
    ⟨Q.val x, (v.A.valuation_le_one_iff _).mp (Q.value_unit_at v x).le⟩
  let b (x : G) : v.A :=
    ⟨(Q.val x)⁻¹, (v.A.valuation_le_one_iff _).mp (by
      rw [map_inv₀, Q.value_unit_at v, inv_one])⟩
  let S : v.A := ∑ x, a x
  let T : v.A := ∑ x, b x
  have hs : (S : ℂ) = Q.gauss := by
    change v.A.subtype (∑ x, a x) = _
    rw [map_sum]
    rfl
  have ht : (T : ℂ) = Q.reciprocal := by
    change v.A.subtype (∑ x, b x) = _
    rw [map_sum]
    rfl
  have he : S * T = (Nat.card Q.radical : v.A) * (Fintype.card G : v.A) := by
    apply Subtype.ext
    change v.A.subtype (S * T) =
      v.A.subtype ((Nat.card Q.radical : v.A) * (Fintype.card G : v.A))
    rw [map_mul, map_mul, map_natCast, map_natCast]
    exact (congrArg₂ (· * ·) hs ht).trans (Q.gauss_product h)
  have hr : (Nat.card Q.radical : k) ≠ 0 :=
    divisor_unit hG (Nat.card_eq_fintype_card (α := G) ▸ Q.radical.card_addSubgroup_dvd_card)
  have hu : v.reduce S * v.reduce T ≠ 0 := by
    rw [← map_mul, he, map_mul, map_natCast, map_natCast]
    exact mul_ne_zero hr hG
  rw [← hs]
  exact (v.unit_iff S).mp (left_ne_zero_of_mul hu)

end Holant.Quadratic.Phase
