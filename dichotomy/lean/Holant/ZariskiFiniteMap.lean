import Holant.ZariskiSpecialization
import Mathlib.Topology.Sequences

/-! Lifting an ordinary closure point through a finite polynomial map via a
specialization whose value distinguishes the chosen point in its fiber. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Interpolation

open Filter Polynomial Set Topology

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem exists_polynomial_separator_of_specialization {S : Set (I → ℂ)}
    (f : (I → ℂ) → J → ℂ) (coordinatePolynomials : I → Polynomial (MvPolynomial J ℂ))
    (hpi : ∀ i, (coordinatePolynomials i).Monic)
    (hcoords : ∀ x ∈ S, ∀ i,
      (coordinatePolynomials i).eval₂ (MvPolynomial.eval (f x)) (x i) = 0)
    (x : I → ℂ) :
    ∃ Q : MvPolynomial I ℂ, ∀ w ∈ S, f w = f x →
      MvPolynomial.eval w Q = MvPolynomial.eval x Q → w = x := by
  classical
  let pi (i : I) := (coordinatePolynomials i).map (MvPolynomial.eval (f x))
  let roots (i : I) := (pi i).roots.toFinset.erase (x i)
  let Q : MvPolynomial I ℂ := ∏ i, ∏ a ∈ roots i, (MvPolynomial.X i - MvPolynomial.C a)
  have hx : MvPolynomial.eval x Q ≠ 0 := by
    simp only [Q, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun a ha => ?_
    exact sub_ne_zero.mpr (Finset.ne_of_mem_erase ha).symm
  refine ⟨Q, fun w hw hfw hQ => ?_⟩
  by_contra! h
  have hn : ∃ i, w i ≠ x i := Function.ne_iff.mp h
  obtain ⟨i, hi⟩ := hn
  have hr : (pi i).IsRoot (w i) := by
    rw [show pi i = (coordinatePolynomials i).map (MvPolynomial.eval (f x)) from rfl, ← hfw]
    exact (eval₂_eq_eval_map _).symm.trans (hcoords w hw i)
  have hmem : w i ∈ roots i :=
    Finset.mem_erase.mpr ⟨hi, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots ((hpi i).map _).ne_zero).mpr hr)⟩
  have he : MvPolynomial.eval w Q = 0 := by
    simp only [Q, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero hmem (sub_self _))
  exact hx (hQ ▸ he)

/-- The coordinate relations bound the lifts near the base point. A
single additional monic relation suffices to pick out a chosen lift. -/
theorem mem_closure_of_finite_specialization {S : Set (I → ℂ)}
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
    {U : Set (J → ℂ)} (hU : f x ∈ closure U) :
    x ∈ closure {w | w ∈ S ∧ f w ∈ U} := by
  have hh := mem_closure_root_specialization hP hU hroot
  obtain ⟨ys, hys, hylim⟩ := mem_closure_iff_seq_limit.mp hh
  choose ws hw hfw hbw using fun n => hlift (ys n).1 (ys n).2 (hys n).2
  have hfws : Tendsto (f ∘ ws) atTop (𝓝 (f x)) :=
    ((continuous_fst.tendsto (f x,b x)).comp hylim).congr (fun n => (hfw n).symm)
  have hbws : Tendsto (b ∘ ws) atTop (𝓝 (b x)) :=
    ((continuous_snd.tendsto (f x,b x)).comp hylim).congr (fun n => (hbw n).symm)
  choose bounds hbounds using fun i => eventually_bounded_specialized_roots (hpi i) (f x)
  let box : Set (I → ℂ) := {w | ∀ i, w i ∈ Metric.closedBall (0 : ℂ) (bounds i)}
  have hbox : IsCompact box := isCompact_pi_infinite (fun i => isCompact_closedBall 0 (bounds i))
  have hev : ∀ᶠ n in atTop, ws n ∈ box := by
    have hi (i : I) : ∀ᶠ n in atTop, ws n i ∈ Metric.closedBall (0 : ℂ) (bounds i) := by
      filter_upwards [hfws.eventually (hbounds i)] with n hn
      have hnorm := hn (ws n i) (hcoords (ws n) (hw n) i)
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    exact (eventually_all.mpr hi).mono fun _ hn => hn
  obtain ⟨w, _, φ, hφ, hwlim⟩ := hbox.tendsto_subseq' hev.frequently
  have hwS : w ∈ S := hS.mem_of_tendsto hwlim (Eventually.of_forall fun n => hw (φ n))
  have hfwx : f w = f x := tendsto_nhds_unique ((hf.tendsto w).comp hwlim)
    (hfws.comp hφ.tendsto_atTop)
  have hbwx : b w = b x := tendsto_nhds_unique ((hb.tendsto w).comp hwlim)
    (hbws.comp hφ.tendsto_atTop)
  have hwe := hsep w hwS hfwx hbwx
  rw [← hwe]
  apply mem_closure_iff_seq_limit.mpr
  exact ⟨ws ∘ φ, fun n => ⟨hw (φ n), (hfw (φ n)).symm ▸ (hys (φ n)).1⟩, hwlim⟩

end Holant.Interpolation
