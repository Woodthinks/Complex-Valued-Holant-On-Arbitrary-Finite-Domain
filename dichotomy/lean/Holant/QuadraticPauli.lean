import Holant.QuadraticFourier
import Mathlib.Analysis.Complex.Basic

/-!
# The generalized Pauli expectation test

On a finite group, the translated rows of a nonnegative function z with
z(0)=1 force all its positive values to equal one when every pair of
intersecting rows is proportional. Applied to a squared expectation this
produces the eigenline condition needed by the Fourier argument.
-/

set_option autoImplicit false

namespace Holant.Quadratic

variable {A G B : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup B]

/-- The minor test on two rows whose supports meet at one column. -/
def BlockRankOne (z : A → ℝ) : Prop :=
  ∀ p q r, z (p+r) ≠ 0 → z (q+r) ≠ 0 →
    ∀ t, z (p+r) * z (q+t) = z (q+r) * z (p+t)

theorem positive_is_one [Fintype A] {z : A → ℝ} (hn : ∀ x, 0 ≤ z x)
    (h0 : z 0 = 1) (hm : BlockRankOne z) {x : A} (hx : z x ≠ 0) : z x = 1 := by
  have ha (t : A) : z (x+t) = z x * z t := by
    have h := hm 0 x 0 (by rw [zero_add,h0]; exact one_ne_zero)
      (by rwa [add_zero]) t
    simpa only [zero_add,add_zero,h0,one_mul] using h
  have hp (n : ℕ) : z (n • x) = z x ^ n := by
    induction n with
    | zero => rw [zero_smul,h0,pow_zero]
    | succ n ih => rw [succ_nsmul,add_comm,ha,ih,pow_succ']
  apply (pow_left_inj₀ (hn x) zero_le_one (show Fintype.card A ≠ 0 from Fintype.card_pos.ne')).mp
  rw [← hp,card_nsmul_eq_zero,h0,one_pow]

namespace Characters

variable (P : Characters G B ℂ) [Fintype G] [Fintype B]

omit [Fintype B] in
theorem unitary (b : B) (x : G) : Complex.normSq (P.val b x) = 1 := by
  have hp (n : ℕ) : P.val b (n • x) = P.val b x ^ n := by
    induction n with
    | zero => rw [zero_smul,P.zero,pow_zero]
    | succ n ih => rw [succ_nsmul,P.add,ih,pow_succ]
  apply (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one
    (show Fintype.card G ≠ 0 from Fintype.card_pos.ne')).mp
  rw [← map_pow,← hp,card_nsmul_eq_zero,P.zero,Complex.normSq_one,one_pow]

noncomputable def mass (v : G → ℂ) (p : G × B) :=
  Complex.normSq (P.expectation v (fun x => star (v x)) p.1 p.2)

variable (v : G → ℂ) (hn : (∑ x, Complex.normSq (v x)) = 1)

include hn in
omit [Fintype B] in
theorem origin : P.expectation v (fun x => star (v x)) 0 0 = 1 := by
  unfold expectation
  simp only [P.zero_left,mul_one,add_zero,mul_comm _ (v _),Complex.star_def,
    Complex.mul_conj,← Complex.ofReal_sum,hn,Complex.ofReal_one]

include hn in
omit [Fintype B] in
theorem mass_zero : P.mass v 0 = 1 := by
  change Complex.normSq (P.expectation v (fun x => star (v x)) 0 0) = 1
  rw [P.origin v hn,Complex.normSq_one]

include hn in
omit [Fintype B] in
theorem projection_error (a : G) (b : B) :
    let E := P.expectation v (fun x => star (v x)) a b
    (∑ x, Complex.normSq (P.val b x * v x - E * v (x+a))) = 1 - Complex.normSq E := by
  let E := P.expectation v (fun x => star (v x)) a b
  have hv : (∑ x, Complex.normSq (v (x+a))) = 1 :=
    (Equiv.sum_comp (Equiv.addRight a) (fun x => Complex.normSq (v x))).trans hn
  have hc : (∑ x, P.val b x * v x * starRingEnd ℂ (E * v (x+a))) = E * starRingEnd ℂ E := by
    change _ = (∑ x, star (v (x+a)) * P.val b x * v x) * starRingEnd ℂ E
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_mul,Complex.star_def]
    ac_rfl
  dsimp only
  change (∑ x, Complex.normSq (P.val b x * v x - E * v (x+a))) = 1 - Complex.normSq E
  simp only [Complex.normSq_sub,Complex.normSq_mul,P.unitary,one_mul,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Complex.re_sum,hc,Complex.mul_conj,Complex.ofReal_re,hn,hv]
  ring

include hn in
theorem eigenlines (h : BlockRankOne (P.mass v)) :
    P.Eigenlines v (fun x => star (v x)) := by
  intro a b he x
  have hm : P.mass v (a,b) ≠ 0 := fun hz => he (Complex.normSq_eq_zero.mp hz)
  have hone := positive_is_one (z := P.mass v) (fun z => Complex.normSq_nonneg _) (P.mass_zero v hn) h hm
  have herr := P.projection_error v hn a b
  change Complex.normSq (P.expectation v (fun t => star (v t)) a b) = 1 at hone
  dsimp only at herr
  rw [hone,sub_self] at herr
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg
      (f := fun t => Complex.normSq (P.val b t * v t -
        P.expectation v (fun z => star (v z)) a b * v (t+a)))
      (fun _ _ => Complex.normSq_nonneg _)).mp herr x
      (Finset.mem_univ _)))

include hn in
theorem normalized_chart (h : BlockRankOne (P.mass v)) {y : G} (hy : v y ≠ 0) :
    Chart v y :=
  P.chart (by exact_mod_cast Fintype.card_pos.ne') (P.eigenlines v hn h) (star_ne_zero.mpr hy) hy

end Characters

end Holant.Quadratic

