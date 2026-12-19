import Holant.ZariskiGeneric
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness

/-! An analytic parametrization over a connected open domain has
an irreducible complex Zariski hull and dense generic points. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Set Filter Topology

variable {E J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f : E → J → ℂ}

private theorem analytic_eval (hf : ∀ j, AnalyticOnNhd ℝ (fun x => f x j) U)
    (P : MvPolynomial J ℂ) : AnalyticOnNhd ℝ (fun x => MvPolynomial.eval (f x) P) U := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using
      (analyticOnNhd_const (𝕜 := ℝ) (v := a) (s := U))
  | add P Q hP hQ =>
    have hEq : (fun x => MvPolynomial.eval (f x) (P + Q)) =
        (fun x => MvPolynomial.eval (f x) P) + (fun x => MvPolynomial.eval (f x) Q) :=
      funext fun x => map_add (MvPolynomial.eval (f x)) P Q
    rw [hEq]
    exact hP.add hQ
  | mul_X P j hP =>
    have hEq : (fun x => MvPolynomial.eval (f x) (P * MvPolynomial.X j)) =
        (fun x => MvPolynomial.eval (f x) P) * (fun x => f x j) :=
      funext fun x => by simp only [map_mul, MvPolynomial.eval_X, Pi.mul_apply]
    rw [hEq]
    exact hP.mul (hf j)

private theorem dense_analytic_nonzero (ho : IsOpen U) (hc : IsPreconnected U)
    {g : E → ℂ} (hg : AnalyticOnNhd ℝ g U) (hne : ∃ x ∈ U, g x ≠ 0) :
    Dense {x : U | g x ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro V hV ⟨x, hx⟩
  by_contra hbad
  have hopen := ho.isOpenMap_subtype_val V hV
  have hlocal : g =ᶠ[𝓝 x.val] 0 := by
    filter_upwards [hopen.mem_nhds (mem_image_of_mem Subtype.val hx)] with z hz
    obtain ⟨w, hw, rfl⟩ := hz
    by_contra hw₀
    exact hbad ⟨w, hw, hw₀⟩
  obtain ⟨y, hy, hy₀⟩ := hne
  exact hy₀ (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc x.property hlocal hy)

/-- On a connected analytic chart, a polynomial product vanishing on the
image has a factor vanishing on the entire image. -/
theorem polynomial_product_zero_analytic (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ j, AnalyticOnNhd ℝ (fun x => f x j) U) (P Q : MvPolynomial J ℂ)
    (hzero : ∀ x ∈ U, MvPolynomial.eval (f x) (P * Q) = 0) :
    (∀ x ∈ U, MvPolynomial.eval (f x) P = 0) ∨
      ∀ x ∈ U, MvPolynomial.eval (f x) Q = 0 := by
  by_cases h : ∀ x ∈ U, MvPolynomial.eval (f x) P = 0
  · exact Or.inl h
  apply Or.inr
  push Not at h
  obtain ⟨x, hx, hx₀⟩ := h
  have hlocal : (fun y => MvPolynomial.eval (f y) Q) =ᶠ[𝓝 x] 0 := by
    filter_upwards [ho.mem_nhds hx, ((analytic_eval hf P) x hx).continuousAt.eventually_ne hx₀]
      with y hy hy₀
    have he := hzero y hy
    rw [map_mul] at he
    exact (mul_eq_zero.mp he).resolve_left hy₀
  exact fun y hy => (analytic_eval hf Q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hlocal hy

/-- Irreducibility of the hull of a connected analytic chart, expressed
directly by containment in a union of two algebraic sets. -/
theorem hull_analytic_image_union (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ j, AnalyticOnNhd ℝ (fun x => f x j) U) {S T : Set (J → ℂ)}
    (h : hull (f '' U) ⊆ hull S ∪ hull T) :
    hull (f '' U) ⊆ hull S ∨ hull (f '' U) ⊆ hull T := by
  by_contra hn
  push Not at hn
  obtain ⟨x, hx, hxS⟩ := Set.not_subset.mp hn.1
  obtain ⟨y, hy, hyT⟩ := Set.not_subset.mp hn.2
  change ¬(∀ P : MvPolynomial J ℂ,
    (∀ z ∈ S, MvPolynomial.eval z P = 0) → MvPolynomial.eval x P = 0) at hxS
  change ¬(∀ Q : MvPolynomial J ℂ,
    (∀ z ∈ T, MvPolynomial.eval z Q = 0) → MvPolynomial.eval y Q = 0) at hyT
  push Not at hxS hyT
  obtain ⟨P, hP, hxP⟩ := hxS
  obtain ⟨Q, hQ, hyQ⟩ := hyT
  have he (z : E) (hz : z ∈ U) : MvPolynomial.eval (f z) (P * Q) = 0 := by
    rw [map_mul, mul_eq_zero]
    exact (h (subset_hull _ (mem_image_of_mem f hz))).imp (fun hS => hS P hP) (fun hT => hT Q hQ)
  rcases polynomial_product_zero_analytic ho hc hf P Q he with h₁ | h₂
  · exact hxP (hx P (by rintro _ ⟨z, hz, rfl⟩; exact h₁ z hz))
  · exact hyQ (hy Q (by rintro _ ⟨z, hz, rfl⟩; exact h₂ z hz))

/-- Dense generic points on a connected open analytic chart. -/
theorem closure_generic_analytic_image [CompleteSpace E] [Countable J] [CommRing K] [Countable K]
    (φ : K →+* ℂ) (ho : IsOpen U) (hc : IsPreconnected U)
    (hf : ∀ j, AnalyticOnNhd ℝ (fun x => f x j) U) :
    closure {y | y ∈ f '' U ∧ GenericOver φ (f '' U) y} = closure (f '' U) := by
  let F (x : U) := f x.val
  have hr : range F = f '' U := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩, fun ⟨x, hU, hx⟩ => ⟨⟨x, hU⟩, hx⟩⟩
  rw [← hr]
  have hF : Continuous F := continuous_pi fun i => (hf i).continuousOn.domRestrict
  let : BaireSpace U := ho.baireSpace
  apply closure_generic_of_dense φ hF
  have ht (P : MvPolynomial J K) :
      AnalyticOnNhd ℝ (fun x => MvPolynomial.eval₂ φ (f x) P) U := by
    simpa only [MvPolynomial.eval₂_eq_eval_map] using analytic_eval hf (MvPolynomial.map φ P)
  apply dense_generic_of_tests φ F
  · intro P
    exact isOpen_ne_fun (ht P).continuousOn.domRestrict continuous_const
  · intro P hne
    obtain ⟨x, hx⟩ := hne
    exact dense_analytic_nonzero ho hc (ht P) ⟨x.val, x.property, hx⟩

end Holant.Interpolation
