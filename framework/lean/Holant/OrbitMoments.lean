import Holant.OrbitGrid

/-! Vanishing moment tests for one marked copy, and separation of two
unitary orbits using only unmarked moments. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge

open _root_.Holant.Directed MeasureTheory Moments
variable {D : Type} [Fintype D] [DecidableEq D] [CompactSpace (Rot D)]
  [MeasurableSpace (K D)] [BorelSpace (K D)]
  {μ : Measure (K D)} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

theorem marked_moments {T : Four D} (hb : Balanced T) (R : Four D)
    (h : ∀ n, moment μ (overlap T T) (overlap T R) n = 0) : hsPair T R = 0 := by
  by_contra hn
  let c := star (hsPair T R)
  have hu : 0 < (hsPair T (c • R)).re := by
    rw [pair_smul,show c = star (hsPair T R) from rfl, mul_comm,Complex.star_def,
      Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hn
  have ht : 0 < energy T := by
    refine lt_of_le_of_ne (energy_nonneg T) fun e => hn ?_
    rw [(energy_eq_zero_iff T).mp e.symm]
    simp [hsPair]
  obtain ⟨n,hne⟩ := separate (μ := μ) (x := overlap T T)
    (y := fun _ => 0) (k := fun _ => 0) (orbit_grid T)
    (overlap_cont T T) continuous_const (overlap_cont T (c • R)) continuous_const
    (overlap_bound T T le_rfl) (fun _ => by simpa using ht.le)
    hu (tangent_overlap hb _) ht (fun _ => by simp)
  have he (u : K D) : overlap T (c • R) u = c * overlap T R u := by
    rw [overlap,rot_smul,pair_smul,overlap]
  apply hne
  simp only [moment,he,mul_left_comm _ c, integral_const_mul,mul_zero,integral_zero]
  exact mul_eq_zero_of_right c (h n)

theorem moments_recover {T S : Four D} (hb : Balanced T) (hs : energy S ≤ energy T)
    (h : ∀ n, moment μ (overlap T T) (fun _ => 1) n =
      moment μ (overlap T S) (fun _ => 1) n) : ∃ u, rotate u S = T := by
  by_contra! hn
  let f (g : K D) := energy T - (overlap T S g).re
  have hc : Continuous f := continuous_const.sub (Complex.continuous_re.comp (overlap_cont T S))
  obtain ⟨g,_,hg⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hp : 0 < f g := by
    have he : 0 < energy (rotate g S - T) :=
      lt_of_le_of_ne (energy_nonneg _) (fun e => hn g (sub_eq_zero.mp ((energy_eq_zero_iff _).mp e.symm)))
    rw [pair_re,rotate_energy] at he
    unfold f overlap
    linarith
  have ha : Moments.Tangent (energy T) (overlap T T) (fun _ => 1) 1 := by
    intro ε hε
    obtain ⟨d,hd,he⟩ := tangent_overlap hb T ε hε
    exact ⟨d,hd,fun i hi => ⟨(he i hi).1, by simpa using hε.le⟩⟩
  obtain ⟨n,hne⟩ := separate (μ := μ) (x := overlap T T) (y := overlap T S) (k := fun _ => 1)
    (orbit_grid T) (overlap_cont T T) (overlap_cont T S) continuous_const continuous_const
    (overlap_bound T T le_rfl) (overlap_bound T S hs) (by simp) ha hp
    (fun u => hg (Set.mem_univ u))
  exact hne (h n)

end Holant.Gauge
