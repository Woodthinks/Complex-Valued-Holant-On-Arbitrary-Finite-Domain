import Holant.ZariskiFiniteMap
import Mathlib.Algebra.Ring.GeomSum

/-! Near a real point where the coordinate specializations have simple
roots, local lifting through a finite complex polynomial map gives real
lifts of nearby real base points. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Filter Polynomial Set Topology

variable {I J : Type}

private def dividedSpecialization (P : Polynomial (MvPolynomial J ℂ))
    (w : (J → ℂ) × ℂ × ℂ) : ℂ :=
  ∑ i ∈ Finset.range (P.natDegree + 1),
    MvPolynomial.eval w.1 (P.coeff i) *
      ∑ j ∈ Finset.range i, w.2.1 ^ j * w.2.2 ^ (i - 1 - j)

private theorem continuous_dividedSpecialization (P : Polynomial (MvPolynomial J ℂ)) :
    Continuous (dividedSpecialization P) := by
  apply continuous_finsetSum
  intro i _
  apply ((MvPolynomial.continuous_eval (P.coeff i)).comp continuous_fst).mul
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_fst.comp continuous_snd).pow j).mul
      ((continuous_snd.comp continuous_snd).pow (i - 1 - j))

private theorem mul_dividedSpecialization (P : Polynomial (MvPolynomial J ℂ))
    (u : J → ℂ) (y z : ℂ) :
    (y - z) * dividedSpecialization P (u,y,z) =
      P.eval₂ (MvPolynomial.eval u) y - P.eval₂ (MvPolynomial.eval u) z := by
  simp only [dividedSpecialization, Finset.mul_sum, Polynomial.eval₂_eq_sum_range,
    ← Finset.sum_sub_distrib, ← mul_sub]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = MvPolynomial.eval u (P.coeff i) *
        ((y - z) * ∑ j ∈ Finset.range i, y ^ j * z ^ (i - 1 - j)) := by
      simp only [Finset.mul_sum, mul_left_comm (y - z) (MvPolynomial.eval u (P.coeff i))]
    _ = _ := by rw [(Commute.all y z).mul_geom_sum₂]

private theorem dividedSpecialization_diag (P : Polynomial (MvPolynomial J ℂ))
    (u : J → ℂ) (x : ℂ) :
    dividedSpecialization P (u,x,x) = P.derivative.eval₂ (MvPolynomial.eval u) x := by
  conv_rhs => rw [P.as_sum_range]
  simp only [dividedSpecialization, derivative_sum, eval₂_finsetSum, derivative_monomial,
    eval₂_monomial, map_mul, map_natCast]
  apply Finset.sum_congr rfl
  intro i _
  have hterm (j : ℕ) (hj : j ∈ Finset.range i) : x ^ j * x ^ (i - 1 - j) = x ^ (i - 1) := by
    rw [← pow_add]
    have hji := Finset.mem_range.mp hj
    congr 1
    omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem locally_unique_specialized_root {P : Polynomial (MvPolynomial J ℂ)}
    {u : J → ℂ} {x : ℂ} (hsimple : P.derivative.eval₂ (MvPolynomial.eval u) x ≠ 0) :
    ∃ V ∈ 𝓝 u, ∃ W ∈ 𝓝 x, ∀ v ∈ V, ∀ y ∈ W, ∀ z ∈ W,
      P.eval₂ (MvPolynomial.eval v) y = 0 → P.eval₂ (MvPolynomial.eval v) z = 0 → y = z := by
  have hd : dividedSpecialization P (u,x,x) ≠ 0 :=
    (dividedSpecialization_diag P u x).symm ▸ hsimple
  have hn : {w | dividedSpecialization P w ≠ 0} ∈ 𝓝 (u,x,x) :=
    (isOpen_ne_fun (continuous_dividedSpecialization P) continuous_const).mem_nhds hd
  rw [nhds_prod_eq] at hn
  obtain ⟨V, hV, W₀, hW₀, hsub⟩ := Filter.mem_prod_iff.mp hn
  rw [nhds_prod_eq] at hW₀
  obtain ⟨W₁, hW₁, W₂, hW₂, hsub'⟩ := Filter.mem_prod_iff.mp hW₀
  refine ⟨V, hV, W₁ ∩ W₂, inter_mem hW₁ hW₂, fun v hv y hy z hz hy0 hz0 => ?_⟩
  have hne : dividedSpecialization P (v,y,z) ≠ 0 := hsub ⟨hv, hsub' ⟨hy.1,hz.2⟩⟩
  have he := mul_dividedSpecialization P v y z
  rw [hy0, hz0, sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hne)

variable [Fintype I] [Fintype J]

theorem image_finite_specialization_mem_nhds {S : Set (I → ℂ)}
    (hS : IsClosed S) {f : (I → ℂ) → J → ℂ} (hf : Continuous f)
    (coordinatePolynomials : I → Polynomial (MvPolynomial J ℂ))
    (hpi : ∀ i, (coordinatePolynomials i).Monic)
    (hcoords : ∀ x ∈ S, ∀ i,
      (coordinatePolynomials i).eval₂ (MvPolynomial.eval (f x)) (x i) = 0)
    {x : I → ℂ} {b : (I → ℂ) → ℂ} (hb : Continuous b)
    {P : Polynomial (MvPolynomial J ℂ)} (hP : P.Monic)
    (hroot : P.eval₂ (MvPolynomial.eval (f x)) (b x) = 0)
    (hlift : ∀ y z, P.eval₂ (MvPolynomial.eval y) z = 0 →
      ∃ w ∈ S, f w = y ∧ b w = z)
    (hsep : ∀ w ∈ S, f w = f x → b w = b x → w = x)
    {V : Set (I → ℂ)} (hV : V ∈ 𝓝 x) :
    f '' (S ∩ V) ∈ 𝓝 (f x) := by
  by_contra hn
  have hx : f x ∈ closure (f '' (S ∩ V))ᶜ := by
    rwa [closure_compl, mem_compl_iff, mem_interior_iff_mem_nhds]
  have hcl := mem_closure_of_finite_specialization hS hf coordinatePolynomials hpi hcoords
    hb hP hroot hlift hsep hx
  obtain ⟨w, ⟨hw, hfw⟩, hwV⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hV).exists
  exact hfw ⟨w, ⟨hw, hwV⟩, rfl⟩

theorem eventually_real_lift_of_finite_specialization {S : Set (I → ℂ)}
    (hS : IsClosed S) (hconj : ∀ w ∈ S, star ∘ w ∈ S)
    {f : (I → ℂ) → J → ℂ} (hf : Continuous f)
    (hfconj : ∀ w ∈ S, f (star ∘ w) = star ∘ f w)
    (coordinatePolynomials : I → Polynomial (MvPolynomial J ℂ))
    (hpi : ∀ i, (coordinatePolynomials i).Monic)
    (hcoords : ∀ w ∈ S, ∀ i,
      (coordinatePolynomials i).eval₂ (MvPolynomial.eval (f w)) (w i) = 0)
    {x : I → ℂ} (hx : star ∘ x = x)
    (hsimple : ∀ i, (coordinatePolynomials i).derivative.eval₂
      (MvPolynomial.eval (f x)) (x i) ≠ 0)
    {b : (I → ℂ) → ℂ} (hb : Continuous b)
    {P : Polynomial (MvPolynomial J ℂ)} (hP : P.Monic)
    (hroot : P.eval₂ (MvPolynomial.eval (f x)) (b x) = 0)
    (hlift : ∀ y z, P.eval₂ (MvPolynomial.eval y) z = 0 →
      ∃ w ∈ S, f w = y ∧ b w = z)
    (hsep : ∀ w ∈ S, f w = f x → b w = b x → w = x) :
    ∀ᶠ y in 𝓝 (f x), star ∘ y = y → ∃ w ∈ S, f w = y ∧ star ∘ w = w := by
  choose V hV W hW hu using fun i => locally_unique_specialized_root (hsimple i)
  have hVW (i : I) : ∀ᶠ w in 𝓝 x, w i ∈ W i ∧ star (w i) ∈ W i := by
    have he : Tendsto (fun w : I → ℂ => star (w i)) (𝓝 x) (𝓝 (x i)) := by
      have hxi : star (x i) = x i := congrFun hx i
      rw [← hxi]
      exact (continuous_star.comp (continuous_apply i)).tendsto x
    exact (((continuous_apply i).tendsto x).eventually (hW i)).and (he.eventually (hW i))
  have hnbhd : {w | ∀ i, w i ∈ W i ∧ star (w i) ∈ W i} ∈ 𝓝 x :=
    eventually_all.mpr hVW
  have him := image_finite_specialization_mem_nhds hS hf coordinatePolynomials hpi hcoords
    hb hP hroot hlift hsep hnbhd
  filter_upwards [him, eventually_all.mpr hV] with y hy hyV hreal
  obtain ⟨w, ⟨hw, hwW⟩, rfl⟩ := hy
  have hcw : f (star ∘ w) = f w := (hfconj w hw).trans hreal
  refine ⟨w, hw, rfl, funext fun i => ?_⟩
  have hcoord := hcoords (star ∘ w) (hconj w hw) i
  rw [hcw] at hcoord
  exact hu i _ (hyV i) _ (hwW i).2 _ (hwW i).1 hcoord (hcoords w hw i)

end Holant.Interpolation
