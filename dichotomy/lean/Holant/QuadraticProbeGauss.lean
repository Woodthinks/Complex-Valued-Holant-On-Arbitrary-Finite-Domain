import Holant.ScalarProbeUnits

/-! Quadratic probe sums with common polar form differ only by a phase value.
The comparison uses a nonzero Fourier coefficient of the quotient character. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Quadratic.Phase
open Finset
open scoped Classical
variable {G K : Type} [AddCommGroup G] [Fintype G] [Field K]
  (Q R : Phase G K)

theorem gauss_translate_of_pair (hp : Q.pair = R.pair)
    (hq : Q.gauss ≠ 0) (hr : R.reciprocal ≠ 0) :
    ∃ d : G, ∀ x, Q.val (x+d) = Q.val d * R.val x := by
  let c (d x : G) := (Q.val x / R.val x) * Q.pair d x
  have hc (d x y : G) : c d (x+y) = c d x * c d y := by
    simp only [c,Q.shift,R.shift,Q.biadd,← hp]
    field_simp [Q.pair_ne x y,R.nz x,R.nz y]
  have hE : Q.gauss * R.reciprocal = ∑ d, Q.val d * ∑ x, c d x := by
    rw [gauss,reciprocal,Finset.sum_mul_sum,Finset.sum_comm]
    calc
      _ = ∑ x, ∑ d, Q.val (x+d) * (R.val x)⁻¹ := by
        apply Finset.sum_congr rfl
        intro x _
        exact (Equiv.sum_comp (Equiv.addLeft x) (fun z => Q.val z * (R.val x)⁻¹)).symm
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun x _ => ?_
        rw [Q.shift,Q.symmetric x d]
        unfold c
        rw [div_eq_mul_inv]
        ac_rfl
  obtain ⟨d,_,hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hE ▸ mul_ne_zero hq hr)
  have hn := right_ne_zero_of_mul hd
  have hconst (x : G) : c d x = 1 := by
    apply mul_left_cancel₀ hn
    rw [mul_one,Finset.sum_mul]
    exact (Finset.sum_congr rfl (fun y _ => (hc d y x).symm)).trans
      (Equiv.sum_comp (Equiv.addRight x) (c d))
  refine ⟨d,fun x => ?_⟩
  have he := hconst x
  change (Q.val x / R.val x) * Q.pair d x = 1 at he
  have hz : (Q.val x * Q.pair d x) / R.val x = 1 := by
    simpa only [div_mul_eq_mul_div] using he
  have h := (div_eq_iff (R.nz x)).mp hz
  rw [Q.shift,Q.symmetric x d, mul_right_comm,h, one_mul,mul_comm]

theorem gauss_scale_of_pair (hp : Q.pair = R.pair) (hq : Q.gauss ≠ 0)
    (hr : R.reciprocal ≠ 0) : ∃ d : G, Q.gauss = Q.val d * R.gauss := by
  obtain ⟨d,hd⟩ := Q.gauss_translate_of_pair R hp hq hr
  refine ⟨d,?_⟩
  calc
    Q.gauss = ∑ x, Q.val (x+d) := (Equiv.sum_comp (Equiv.addRight d) Q.val).symm
    _ = _ := by simp only [hd, ← Finset.mul_sum,gauss]

variable {m : ℕ} (hm : ∀ x : G, m • x = 0)

omit [Fintype G] in
include hm in
theorem value_pow_exponent_sq (x : G) : Q.val x ^ (m*m) = 1 := by
  have hpair (y : G) : Q.pair x y ^ m = 1 := by
    rw [← Q.pair_nsmul,hm,Q.pair_zero]
  have h (n : ℕ) : Q.val (n • x) ^ m = Q.val x ^ (m*n) := by
    induction n with
    | zero => simp [Q.zero]
    | succ n ih =>
      rw [succ_nsmul,Q.shift,mul_pow,mul_pow,Q.symmetric (n • x) x,hpair,mul_one,
        ih,Nat.mul_succ,pow_add]
  rw [← h,hm,Q.zero,one_pow]

omit [Fintype G] in
theorem norm_of_power {z : ℂ} {m : ℕ} (hm : m ≠ 0) (h : z ^ m = 1) :
    star z * z = 1 := by
  apply (PhaseFlow.phase_norm z).mpr
  apply (pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg z) hm).mp
  rw [← map_pow,h,map_one]

omit [Fintype G] in
theorem valuation_of_power {k : Type} [Field k] (ν : Descent.Place k)
    {z : ℂ} {m : ℕ} (hm : m ≠ 0) (h : z ^ m = 1) :
    ν.A.valuation z = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le hm).mp
  rw [← map_pow,h,map_one]

section Complex
variable (U T : Phase G ℂ)

theorem star_gauss_eq_reciprocal : star U.gauss = U.reciprocal := by
  rw [gauss,reciprocal,star_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  apply mul_right_cancel₀ (U.nz x)
  rw [inv_mul_cancel₀ (U.nz x)]
  exact norm_of_power (mul_ne_zero Fintype.card_pos.ne' Fintype.card_pos.ne')
    (U.value_pow_exponent_sq (fun _ => card_nsmul_eq_zero) x)

theorem gauss_star_unit_at {k : Type} [Field k] (ν : Descent.Place k)
    (hG : (Fintype.card G : k) ≠ 0) (h : U.gauss ≠ 0) :
    ν.A.valuation (star U.gauss) = 1 := by
  have cast_unit (n : ℕ) (hn : (n : k) ≠ 0) : ν.A.valuation (n : ℂ) = 1 := by
    have he : ν.reduce (n : ν.A) ≠ 0 := by simpa only [map_natCast] using hn
    simpa using (ν.unit_iff (n : ν.A)).mp he
  have hd := U.radical.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α := G)] at hd
  have hr := divisor_unit hG hd
  have e := congrArg ν.A.valuation (U.gauss_product h)
  rw [map_mul,map_mul,U.gauss_unit_at ν hG h,cast_unit _ hr,cast_unit _ hG,one_mul,one_mul] at e
  rwa [U.star_gauss_eq_reciprocal]

theorem gauss_common_power_of_pair {m : ℕ} (hm : ∀ x : G, m • x = 0)
    (hp : U.pair = T.pair) (hU : U.gauss ≠ 0) (hT : T.gauss ≠ 0) :
    U.gauss ^ (m*m) = T.gauss ^ (m*m) := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨x,hx⟩ := U.gauss_scale_of_pair T hp hU (T.reciprocal_ne hcard hT)
  rw [hx,mul_pow,U.value_pow_exponent_sq hm,one_mul]

theorem gauss_common_norm_of_pair (hp : U.pair = T.pair) (hU : U.gauss ≠ 0)
    (hT : T.gauss ≠ 0) : star U.gauss * U.gauss = star T.gauss * T.gauss := by
  have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  obtain ⟨x,hx⟩ := U.gauss_scale_of_pair T hp hU (T.reciprocal_ne hcard hT)
  have h := norm_of_power (mul_ne_zero Fintype.card_pos.ne' Fintype.card_pos.ne')
    (U.value_pow_exponent_sq (fun _ => card_nsmul_eq_zero) x)
  rw [hx,star_mul]
  calc
    _ = (star (U.val x) * U.val x) * (star T.gauss * T.gauss) := by ac_rfl
    _ = _ := by rw [h,one_mul]

end Complex

section Controlled
open PhaseFlow Pauli.Display
variable {B k : Type} [Fintype B] [Field k] (ν : Descent.Place k)

theorem powered_gauss_probe_unit {m : ℕ} (hm : m ≠ 0) (hG : ∀ x : G, m • x = 0)
    (hcard : (Fintype.card G : k) ≠ 0) (Q : B → Phase G ℂ)
    (hpolar : ∀ b b', (Q b).pair = (Q b').pair)
    (c : ℂ) (hcu : ν.A.valuation c = 1) (hcs : ν.A.valuation (star c) = 1)
    (u : B → ℂ) (hu : ∀ b, u b ^ (m*m) = 1)
    (hmass : ν.A.valuation
      (∑ b, star (c * u b * (Q b).gauss) * (c * u b * (Q b).gauss)) = 1) :
    ν.A.valuation (∑ b, (c * u b * (Q b).gauss) ^ (m*m)) = 1 := by
  let a (b : B) := c * u b * (Q b).gauss
  have hn : (∑ b, star (a b) * a b) ≠ 0 := by
    intro he
    change ν.A.valuation (∑ b, star (a b) * a b) = 1 at hmass
    rw [he,map_zero] at hmass
    exact zero_ne_one hmass
  obtain ⟨b₀,_,ha₀⟩ := exists_ne_zero_of_sum_ne_zero hn
  have hv (b : B) (hb : a b ≠ 0) : (Q b).gauss ≠ 0 := right_ne_zero_of_mul hb
  have hb₀ := hv b₀ (right_ne_zero_of_mul ha₀)
  have hpow : m*m ≠ 0 := mul_ne_zero hm hm
  have hp (b : B) (hb : a b ≠ 0) : a b ^ (m*m) = a b₀ ^ (m*m) := by
    simp only [a,mul_pow,hu,mul_one,(Q b).gauss_common_power_of_pair (Q b₀) hG
      (hpolar b b₀) (hv b hb) hb₀]
  have hsize (b : B) (hb : a b ≠ 0) :
      star (a b) * a b = star (a b₀) * a b₀ := by
    have hf (j : B) : star (a j) * a j =
        (star c * c) * (star ((Q j).gauss) * (Q j).gauss) := by
      have hus := norm_of_power hpow (hu j)
      simp only [a,star_mul]
      calc
        _ = (star c * c) * (star (u j) * u j) *
            (star ((Q j).gauss) * (Q j).gauss) := by ac_rfl
        _ = _ := by rw [hus,mul_one]
    rw [hf,hf,(Q b).gauss_common_norm_of_pair (Q b₀) (hpolar b b₀) (hv b hb) hb₀]
  have hval : ν.A.valuation (a b₀) = 1 := by
    dsimp only [a]
    rw [map_mul,map_mul,hcu,valuation_of_power ν hpow (hu b₀),
      (Q b₀).gauss_unit_at ν hcard hb₀,one_mul,one_mul]
  have hstar : ν.A.valuation (star (a b₀)) = 1 := by
    dsimp only [a]
    rw [star_mul',star_mul',map_mul,map_mul,hcs,
      valuation_of_power ν hpow (by rw [← star_pow,hu,star_one]),
      (Q b₀).gauss_star_unit_at ν hcard hb₀,one_mul,one_mul]
  exact powered_probe_unit_of_parseval ν a (m*m) hpow hp hsize hval hstar hmass

end Controlled

end Holant.Quadratic.Phase
