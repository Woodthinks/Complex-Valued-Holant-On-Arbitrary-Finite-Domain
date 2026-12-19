import Holant.ZariskiRealComponents

/-! A prime affine component with real points off every proper
principal cut is obtained from an ideal over the real coefficients. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation
open MvPolynomial
open scoped Classical

variable {I : Type}

abbrev realCoeff : MvPolynomial I ℝ →+* MvPolynomial I ℂ := MvPolynomial.map Complex.ofRealHom

abbrev conjugatePoly (p : MvPolynomial I ℂ) : MvPolynomial I ℂ :=
  MvPolynomial.map Complex.conjAe.toRingHom p

theorem eval_conjugatePoly_real {x : I → ℂ} (hx : ∀ i, star (x i) = x i)
    (p : MvPolynomial I ℂ) :
    MvPolynomial.eval x (conjugatePoly p) = star (MvPolynomial.eval x p) := by
  have ht : Complex.conjAe.toRingHom ∘ x = x := funext hx
  have h := MvPolynomial.map_eval Complex.conjAe.toRingHom x p
  rw [ht] at h
  exact h.symm

theorem conjugatePoly_mem_of_real_dense {P : Ideal (MvPolynomial I ℂ)}
    (h : ∀ p ∉ P, ∃ x ∈ realSlice (idealPoints P), MvPolynomial.eval x p ≠ 0)
    {p : MvPolynomial I ℂ} (hp : p ∈ P) : conjugatePoly p ∈ P := by
  by_contra hq
  obtain ⟨x,hx,hne⟩ := h _ hq
  apply hne
  rw [eval_conjugatePoly_real hx.2, hx.1 _ hp, star_zero]

private def realCoefficients (p : MvPolynomial I ℂ) (f : ℂ → ℝ) : MvPolynomial I ℝ :=
  ∑ s ∈ p.support, monomial s (f (p.coeff s))

private theorem coeff_realCoefficients (p : MvPolynomial I ℂ) {f : ℂ → ℝ} (hf : f 0 = 0)
    (s : I →₀ ℕ) : (realCoefficients p f).coeff s = f (p.coeff s) := by
  rw [realCoefficients, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hn
    rw [notMem_support_iff.mp hn, hf]

private theorem add_coefficient (p q : MvPolynomial I ℂ) (s : I →₀ ℕ) :
    (p + q).coeff s = p.coeff s + q.coeff s := map_add (coeffAddMonoidHom s) p q

private theorem sub_coefficient (p q : MvPolynomial I ℂ) (s : I →₀ ℕ) :
    (p - q).coeff s = p.coeff s - q.coeff s := map_sub (coeffAddMonoidHom s) p q

theorem real_polynomial_parts (p : MvPolynomial I ℂ) :
    ∃ a b : MvPolynomial I ℝ,
      p = realCoeff a + C Complex.I * realCoeff b ∧
      C (2 : ℂ) * realCoeff a = p + conjugatePoly p ∧
      C (2 * Complex.I) * realCoeff b = p - conjugatePoly p := by
  let a := realCoefficients p Complex.re
  let b := realCoefficients p Complex.im
  have hRe := coeff_realCoefficients (f := Complex.re) p Complex.zero_re
  have hIm := coeff_realCoefficients (f := Complex.im) p Complex.zero_im
  refine ⟨a,b,?_,?_,?_⟩
  · ext s
    simp only [add_coefficient, coeff_C_mul, realCoeff, coeff_map, a, b, hRe, hIm]
    change p.coeff s = ((p.coeff s).re : ℂ) + Complex.I * (p.coeff s).im
    rw [mul_comm Complex.I, Complex.re_add_im]
  · ext s
    simp only [coeff_C_mul, add_coefficient, realCoeff, conjugatePoly, coeff_map, a, hRe]
    change (2 : ℂ) * ((p.coeff s).re : ℂ) = p.coeff s + star (p.coeff s)
    apply Complex.ext <;> simp [two_mul]
  · ext s
    simp only [coeff_C_mul, sub_coefficient, realCoeff, conjugatePoly, coeff_map, b, hIm]
    change 2 * Complex.I * ((p.coeff s).im : ℂ) = p.coeff s - star (p.coeff s)
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring

private theorem mem_of_C_mul_mem {P : Ideal (MvPolynomial I ℂ)} {c : ℂ}
    (hc : c ≠ 0) {p : MvPolynomial I ℂ} (hp : C c * p ∈ P) : p ∈ P := by
  have hh := P.mul_mem_left (C c⁻¹) hp
  rwa [← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, map_one, one_mul] at hh

theorem ideal_descends_real {P : Ideal (MvPolynomial I ℂ)}
    (h : ∀ p ∉ P, ∃ x ∈ realSlice (idealPoints P), MvPolynomial.eval x p ≠ 0) :
    (P.comap realCoeff).map realCoeff = P := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl)
  intro p hp
  have hc := conjugatePoly_mem_of_real_dense h hp
  obtain ⟨a,b,he,ha,hb⟩ := real_polynomial_parts p
  have ha' : a ∈ P.comap realCoeff := by
    change realCoeff a ∈ P
    apply mem_of_C_mul_mem (c := 2) (by norm_num)
    rw [ha]
    exact P.add_mem hp hc
  have hb' : b ∈ P.comap realCoeff := by
    change realCoeff b ∈ P
    apply mem_of_C_mul_mem (c := 2 * Complex.I) (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [hb]
    exact P.sub_mem hp hc
  rw [he]
  exact Ideal.add_mem _ (Ideal.mem_map_of_mem _ ha')
    (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hb'))

end Holant.Interpolation
