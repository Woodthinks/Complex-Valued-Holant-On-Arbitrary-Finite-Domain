import Holant.ZariskiPath
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-! Ordinary closure and local bounds for roots of monic polynomial
specializations. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Filter Polynomial Set Topology
open scoped NNReal

variable {J : Type}

theorem continuous_polynomial_specialization (P : Polynomial (MvPolynomial J ℂ)) :
    Continuous (fun w : (J → ℂ) × ℂ => P.eval₂ (MvPolynomial.eval w.1) w.2) := by
  simp_rw [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval (P.coeff i)).comp continuous_fst).mul (continuous_snd.pow i)

private theorem exists_root_near_of_eval_lt {p : ℂ[X]} (hm : p.Monic)
    {z : ℂ} {ε : ℝ} (he : ‖p.eval z‖ < ε ^ p.natDegree) (hε : 0 < ε) :
    ∃ y, p.IsRoot y ∧ dist z y < ε := by
  by_contra! h
  have hs := IsAlgClosed.splits p
  have hprod := Multiset.prod_map_le_prod_map₀ (fun _ : ℂ => ε) (fun y => ‖z - y‖)
    (fun _ _ => hε.le) (s := p.roots) fun y hy => by
      simpa only [dist_eq_norm] using h y ((Polynomial.mem_roots hm.ne_zero).mp hy)
  simp only [Multiset.map_const', Multiset.prod_replicate, ← hs.natDegree_eq_card_roots] at hprod
  have hn : ‖p.eval z‖ = (p.roots.map fun y => ‖z - y‖).prod := by
    rw [hs.eval_eq_prod_roots_of_monic hm]
    exact (p.roots.prod_hom' (normHom : ℂ →*₀ ℝ) (fun y : ℂ => z - y)).symm
  exact he.not_ge (hn.symm ▸ hprod)

set_option maxHeartbeats 800000 in
theorem mem_closure_root_specialization {P : Polynomial (MvPolynomial J ℂ)}
    (hm : P.Monic) {U : Set (J → ℂ)} {u : J → ℂ} (hu : u ∈ closure U) {z : ℂ}
    (hz : P.eval₂ (MvPolynomial.eval u) z = 0) :
    (u,z) ∈ closure {w : (J → ℂ) × ℂ |
      w.1 ∈ U ∧ P.eval₂ (MvPolynomial.eval w.1) w.2 = 0} := by
  rw [mem_closure_iff]
  intro O hO ho
  have hmem : O ∈ (𝓝 u) ×ˢ (𝓝 z) := by
    rw [← nhds_prod_eq]
    exact hO.mem_nhds ho
  obtain ⟨V, hV, W, hW, hsub⟩ := Filter.mem_prod_iff.mp hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
  have hc : Continuous fun v : J → ℂ => ‖P.eval₂ (MvPolynomial.eval v) z‖ :=
    continuous_norm.comp ((continuous_polynomial_specialization P).comp
      (continuous_id.prodMk continuous_const))
  have hclose : ∀ᶠ v in 𝓝 u, ‖P.eval₂ (MvPolynomial.eval v) z‖ < ε ^ P.natDegree :=
    (hc.tendsto u).eventually (p := (· < ε ^ P.natDegree))
      (gt_mem_nhds (by change ‖P.eval₂ (MvPolynomial.eval u) z‖ < ε ^ P.natDegree
                       rw [hz, norm_zero]; exact pow_pos hε _))
  have hfreq := mem_closure_iff_frequently.mp hu
  obtain ⟨v, hv, he, hvV⟩ := (hfreq.and_eventually (hclose.and hV)).exists
  obtain ⟨y, hy, hdist⟩ := exists_root_near_of_eval_lt (hm.map (MvPolynomial.eval v))
    (z := z) (ε := ε)
    (by simpa only [← eval₂_eq_eval_map, hm.natDegree_map] using he) hε
  refine ⟨(v,y), hsub ⟨hvV, hball (Metric.mem_ball.mpr ((dist_comm y z).trans_lt hdist))⟩,
    hv, (eval₂_eq_eval_map _).trans hy⟩

theorem eventually_bounded_specialized_roots {P : Polynomial (MvPolynomial J ℂ)}
    (hm : P.Monic) (u : J → ℂ) :
    ∃ C : ℝ, ∀ᶠ v in 𝓝 u, ∀ z : ℂ, P.eval₂ (MvPolynomial.eval v) z = 0 → ‖z‖ ≤ C := by
  let C : ℝ≥0 := (P.map (MvPolynomial.eval u)).cauchyBound
  have hcoeff (i : Fin P.natDegree) :
      ∀ᶠ v in 𝓝 u, ‖(MvPolynomial.eval v) (P.coeff i)‖₊ < C + 1 := by
    have hc : Continuous fun v : J → ℂ => ‖(MvPolynomial.eval v) (P.coeff i)‖₊ :=
      continuous_nnnorm.comp (MvPolynomial.continuous_eval (P.coeff i))
    have hi : i.val ∈ Finset.range (P.map (MvPolynomial.eval u)).natDegree := by
      rw [hm.natDegree_map]
      exact Finset.mem_range.mpr i.isLt
    have hle : ‖(MvPolynomial.eval u) (P.coeff i)‖₊ ≤ C := by
      have hcu := hm.map (MvPolynomial.eval u)
      simp only [C, cauchyBound, hcu.leadingCoeff, nnnorm_one, div_one]
      have hs := Finset.le_sup (f := fun j => ‖(P.map (MvPolynomial.eval u)).coeff j‖₊) hi
      rw [coeff_map] at hs
      exact hs.trans (le_add_of_nonneg_right zero_le_one)
    exact (hc.tendsto u).eventually (p := (· < C + 1))
      (gt_mem_nhds (hle.trans_lt (lt_add_of_pos_right C zero_lt_one)))
  refine ⟨(C : ℝ) + 2, ?_⟩
  filter_upwards [eventually_all.mpr hcoeff] with v hv z hz
  have hp := hm.map (MvPolynomial.eval v)
  have hr : (P.map (MvPolynomial.eval v)).IsRoot z := (eval₂_eq_eval_map _).symm.trans hz
  have hb := hr.norm_lt_cauchyBound hp.ne_zero
  have hc : (P.map (MvPolynomial.eval v)).cauchyBound ≤ C + 1 + 1 := by
    simp only [cauchyBound, hp.leadingCoeff, nnnorm_one, div_one, add_le_add_iff_right,
      Finset.sup_le_iff, Finset.mem_range, hm.natDegree_map, coeff_map]
    exact fun i hi => (hv ⟨i, hi⟩).le
  have h := hb.le.trans hc
  exact_mod_cast (show ‖z‖₊ ≤ C + 2 by simpa only [add_assoc, one_add_one_eq_two] using h)

end Holant.Interpolation
