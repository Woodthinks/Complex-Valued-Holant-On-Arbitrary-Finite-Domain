import Holant.AffineNormalization
import Holant.ZariskiRealGeneric
import Holant.ZariskiRealSpecialization

/-! A real-dense prime complex component has a real generic point for each
regular projection, given a conjugation-equivariant finite normalization. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Filter Polynomial Set Topology

variable {I J H K : Type} [Fintype I] [Fintype J]

omit [Fintype I] [Fintype J] in
theorem AffineNormalization.base_conj_of_real_reps {L : Ideal (MvPolynomial I ℂ)}
    (N : AffineNormalization L J)
    (hreps : ∀ j, ∃ p : MvPolynomial I ℝ, N.reps j = MvPolynomial.map Complex.ofRealHom p)
    (w : I → ℂ) : N.base (star ∘ w) = star ∘ N.base w := by
  funext j
  obtain ⟨p, hp⟩ := hreps j
  change MvPolynomial.eval (star ∘ w) (N.reps j) = star (MvPolynomial.eval w (N.reps j))
  rw [hp]
  simp only [← MvPolynomial.eval₂_eq_eval_map]
  have hcomp : Complex.conjAe.toRingHom.comp Complex.ofRealHom = Complex.ofRealHom := by
    ext a
    exact Complex.conj_ofReal a
  have he := MvPolynomial.hom_eval₂ p Complex.ofRealHom Complex.conjAe.toRingHom w
  rw [hcomp] at he
  change star (MvPolynomial.eval₂ Complex.ofRealHom w p) =
    MvPolynomial.eval₂ Complex.ofRealHom (star ∘ w) p at he
  exact he.symm

omit [Fintype I] [Fintype J] in
private theorem idealPoints_conj {L : Ideal (MvPolynomial I ℂ)}
    (hreal : ∀ p ∉ L, ∃ x ∈ idealPoints L, (∀ i, star (x i) = x i) ∧ MvPolynomial.eval x p ≠ 0)
    {w : I → ℂ} (hw : w ∈ idealPoints L) : star ∘ w ∈ idealPoints L := by
  intro p hp
  let σ := Complex.conjAe.toRingHom
  have hp' : MvPolynomial.map σ p ∈ L := by
    by_contra hn
    obtain ⟨x, hx, hxreal, hne⟩ := hreal _ hn
    have he := MvPolynomial.map_eval σ x p
    rw [show σ ∘ x = x from funext hxreal, hx _ hp, map_zero] at he
    exact hne he.symm
  have he := MvPolynomial.map_eval σ (star ∘ w) p
  rw [show σ ∘ (star ∘ w) = w from funext fun i => star_star (w i), hw _ hp'] at he
  exact Complex.conjAe.injective (he.trans (map_zero σ).symm)

theorem exists_real_generic_of_affineNormalization [Countable H] [CommRing K] [Countable K]
    (φ : K →+* ℂ) {L : Ideal (MvPolynomial I ℂ)} [L.IsPrime] (N : AffineNormalization L J)
    (hreal : ∀ p ∉ L, ∃ x ∈ idealPoints L, (∀ i, star (x i) = x i) ∧ MvPolynomial.eval x p ≠ 0)
    (hconj : ∀ w ∈ idealPoints L, N.base (star ∘ w) = star ∘ N.base w)
    {g : (I → ℂ) → H → ℂ} (hg : ∀ i, Regular (fun w => g w i)) :
    ∃ x ∈ {w | w ∈ idealPoints L ∧ ∀ i, star (w i) = w i},
      GenericOver φ (g '' idealPoints L) (g x) := by
  classical
  let Q (i : I) := N.polynomial (MvPolynomial.X i)
  have hQ (i : I) : (Q i).Monic := N.polynomial_monic _
  have hcoords (w : I → ℂ) (hw : w ∈ idealPoints L) (i : I) :
      (Q i).eval₂ (MvPolynomial.eval (N.base w)) (w i) = 0 := by
    simpa only [MvPolynomial.eval_X] using N.polynomial_root (MvPolynomial.X i) hw
  choose tests ht0 ht using fun i : I => N.exists_derivative_polynomial (MvPolynomial.X i)
  have hprod : (∏ i, tests i) ∉ L := fun h => by
    obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact ht0 i hi
  obtain ⟨x, hx, hxreal', hx0⟩ := hreal _ hprod
  have hs (i : I) :
      (Q i).derivative.eval₂ (MvPolynomial.eval (N.base x)) (x i) ≠ 0 := by
    have he := ht i x hx
    rw [MvPolynomial.eval_X] at he
    rw [he]
    rw [map_prod] at hx0
    exact Finset.prod_ne_zero_iff.mp hx0 i (Finset.mem_univ i)
  obtain ⟨sep, hsep⟩ := exists_polynomial_separator_of_specialization N.base Q hQ hcoords x
  have hxreal : star ∘ x = x := funext hxreal'
  have hl := eventually_real_lift_of_finite_specialization (idealPoints_closed L)
    (fun _ hw => idealPoints_conj hreal hw) N.continuous_base hconj Q hQ hcoords hxreal hs
    (MvPolynomial.continuous_eval sep) (N.polynomial_monic sep) (N.polynomial_root sep hx)
    (N.exists_lift_of_root sep) hsep
  let v (j : J) : ℝ := (N.base x j).re
  have hv : Complex.ofReal ∘ v = N.base x := by
    have he : star ∘ N.base x = N.base x := by rw [← hconj x hx, hxreal]
    funext j
    have hj : star (N.base x j) = N.base x j := congrFun he j
    have him : (N.base x j).im = 0 := by
      have hs := congrArg Complex.im hj
      simp at hs
      linarith
    exact Complex.ext rfl (by simpa only [Function.comp_apply, Complex.ofReal_im] using him.symm)
  have hc : Continuous (fun y : J → ℝ => Complex.ofReal ∘ y) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hl' := (hc.tendsto v).eventually (hv.symm ▸ hl)
  obtain ⟨U, hUsub, hU, hvU⟩ := mem_nhds_iff.mp hl'
  apply exists_generic_of_open_real_base_lifts φ (fun _ hx => hx.1) N.base g hU ⟨v, hvU⟩
  · intro y hy
    have he : star ∘ (Complex.ofReal ∘ y) = Complex.ofReal ∘ y := by
      funext j
      exact Complex.conj_ofReal (y j)
    obtain ⟨w, hw, hfw, hrealw⟩ := hUsub hy he
    exact ⟨w, ⟨hw, congrFun hrealw⟩, hfw⟩
  · intro P hP
    obtain ⟨p, hp⟩ := Regular.eval hg (MvPolynomial.map φ P)
    have hp' (w : I → ℂ) : MvPolynomial.eval w p = MvPolynomial.eval₂ φ (g w) P :=
      (hp w).trans (MvPolynomial.eval₂_eq_eval_map _ _ _).symm
    have hpn : p ∉ L := fun h => by
      obtain ⟨w, hw, hn⟩ := hP
      exact hn ((hp' w).symm.trans (hw p h))
    refine ⟨(N.polynomial p).coeff 0, N.polynomial_coeff_zero_ne_zero hpn, fun w hw h => ?_⟩
    have he := N.polynomial_root p hw
    rwa [hp', h, Polynomial.eval₂_at_zero] at he

end Holant.Interpolation
