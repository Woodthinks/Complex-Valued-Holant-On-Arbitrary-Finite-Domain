import Holant.ChannelFlagGaussContent
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-! Rationality of orders passes from a transcendence basis to the algebraic extension. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Descent.Place
open Finset Polynomial
open scoped Classical

variable {k : Type} [Field k] (v : Place k) {p : ℕ}

theorem rational_of_tie {x a b : ℂ} (hx : x ≠ 0) {s t : ℚ}
    (ha : v.Has p a s) (hb : v.Has p b t) {i j : ℕ} (hij : i < j)
    (he : v.A.valuation (a * x ^ i) = v.A.valuation (b * x ^ j)) :
    ∃ q,v.Has p x q := by
  let n := j-i
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt hij
  have hj : j = i+n := by unfold n; omega
  have ht : v.A.valuation x ^ n = v.A.valuation (power p (s-t)) := by
    rw [hj,pow_add,← mul_assoc,mul_right_comm b (x ^ i),map_mul,map_mul,
      mul_left_inj' ((map_ne_zero v.A.valuation).mpr (pow_ne_zero i hx))] at he
    rw [power_sub,map_div₀,← ha,← hb,he,map_mul,map_pow,mul_div_cancel_left₀]
    exact hb.trans_ne ((_root_.map_ne_zero _).mpr (power_ne _ _))
  refine ⟨(s-t)/n,?_⟩
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  rw [ht,← map_pow,← power_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem rational_over {B : Subalgebra ℤ ℂ} (h : ∀ b : B,(b:ℂ) ≠ 0 → ∃ q,v.Has p b q)
    {x : ℂ} (hx : x ≠ 0) (ha : IsAlgebraic B x) :
    ∃ q,v.Has p x q := by
  obtain ⟨f,hf,he⟩ := ha
  rw [aeval_eq_sum_range] at he
  simp only [Algebra.smul_def] at he
  have ht : ∃ i ∈ range (f.natDegree+1), (f.coeff i : ℂ) * x^i ≠ 0 := by
    refine ⟨f.natDegree,mem_range.mpr (Nat.lt_succ_self _),mul_ne_zero ?_ (pow_ne_zero _ hx)⟩
    exact fun e => hf (leadingCoeff_eq_zero.mp (Subtype.ext e))
  obtain ⟨i,_,j,_,hne,hi,hj,et⟩ := v.tie _ _ he ht
  obtain ⟨_,ei⟩ := h (f.coeff i) (left_ne_zero_of_mul hi)
  obtain ⟨_,ej⟩ := h (f.coeff j) (left_ne_zero_of_mul hj)
  rcases hne.lt_or_gt with l|l
  · exact v.rational_of_tie hx ei ej l et
  exact v.rational_of_tie hx ej ei l et.symm

theorem rational_gauss (hp : p.Prime) {ι : Type} {x : ι → ℂ}
    (hx : IsTranscendenceBasis ℤ x) (b : MvPolynomial ι ℤ →+* v.A)
    (hb : ∀ f,v.reduce (b f) = 0 → MvPolynomial.C (p:ℤ) ∣ f)
    (he : ∀ f,(b f : ℂ) = MvPolynomial.aeval x f) :
    v.Rational p := by
  intro z hz
  refine v.rational_over (B := Algebra.adjoin ℤ (Set.range x)) ?_ hz (hx.isAlgebraic.1 z)
  intro a ha
  have h : (b (hx.1.repr a) : ℂ) = a := (he _).trans (hx.1.aeval_repr a)
  rw [← h]
  apply v.gauss_order hp b hb
  intro e
  rw [e,map_zero] at h
  exact ha h.symm

end Holant.Descent.Place
