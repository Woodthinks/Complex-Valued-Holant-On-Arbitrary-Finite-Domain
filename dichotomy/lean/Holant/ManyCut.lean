import Holant.ManyGrid
import Holant.ManyAverage
import Holant.CoverSeparation

/-! Vanishing moment tests for one marked copy, and separation of two
unitary orbits using only unmarked moments. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Many

open MeasureTheory Moments Invariant
open Gauge (Rot compact_rot)
section
variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [CompactSpace (Rot D)]
  [MeasurableSpace (Compact C D)] [BorelSpace (Compact C D)]
  {μ : Measure (Compact C D)} [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]

theorem marked_moments {T : Op C D} (hb : Balanced T) (R : Op C D)
    (h : ∀ n, moment μ (overlap T T) (overlap T R) n = 0) : pair T R = 0 := by
  by_contra hn
  let c := star (pair T R)
  have hu : 0 < (pair T (c • R)).re := by
    rw [pair_smul,show c = star (pair T R) from rfl, mul_comm,Complex.star_def,
      Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_pos.mpr hn
  have ht : 0 < normSq T := by
    refine lt_of_le_of_ne (norm_nonneg T) fun e => hn ?_
    rw [(norm_zero T).mp e.symm]
    simp [pair]
  obtain ⟨n,hne⟩ := separate (μ := μ) (x := overlap T T)
    (y := fun _ => 0) (k := fun _ => 0) (orbit_grid T)
    (overlap_cont T T) continuous_const (overlap_cont T (c • R)) continuous_const
    (overlap_bound T T le_rfl) (fun _ => by simpa using ht.le)
    hu (tangent_overlap hb _) ht (fun _ => by simp)
  have he (u : Compact C D) : overlap T (c • R) u = c * overlap T R u := by
    rw [overlap,turn_smul,pair_smul,overlap]
  apply hne
  simp only [moment,he,mul_left_comm _ c, integral_const_mul,mul_zero,integral_zero]
  exact mul_eq_zero_of_right c (h n)

theorem moments_recover {T S : Op C D} (hb : Balanced T) (hs : normSq S ≤ normSq T)
    (h : ∀ n, moment μ (overlap T T) (fun _ => 1) n =
      moment μ (overlap T S) (fun _ => 1) n) : ∃ u, turn u S = T := by
  by_contra! hn
  let f (g : Compact C D) := normSq T - (overlap T S g).re
  have hc : Continuous f := continuous_const.sub (Complex.continuous_re.comp (overlap_cont T S))
  obtain ⟨g,_,hg⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hp : 0 < f g := by
    have he : 0 < normSq (turn g S - T) :=
      lt_of_le_of_ne (norm_nonneg _) (fun e => hn g (sub_eq_zero.mp ((norm_zero _).mp e.symm)))
    rw [pair_re,norm_turn] at he
    unfold f overlap
    linarith
  have ha : Moments.Tangent (normSq T) (overlap T T) (fun _ => 1) 1 := by
    intro ε hε
    obtain ⟨d,hd,he⟩ := tangent_overlap hb T ε hε
    exact ⟨d,hd,fun i hi => ⟨(he i hi).1, by simpa using hε.le⟩⟩
  obtain ⟨n,hne⟩ := separate (μ := μ) (x := overlap T T) (y := overlap T S) (k := fun _ => 1)
    (orbit_grid T) (overlap_cont T T) (overlap_cont T S) continuous_const continuous_const
    (overlap_bound T T le_rfl) (overlap_bound T S hs) (by simp) ha hp
    (fun u => hg (Set.mem_univ u))
  exact hne (h n)

end

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] {T : Op C D}

abbrev CutIndex (C : Type) := (n : ℕ) × (C → Equiv.Perm (Option (Fin n)))

def marked {n : ℕ} (T R : Op C D) : Option (Fin n) → Op C D
  | none => R
  | some _ => T

omit [DecidableEq D] in
theorem close_marked (T R : Op C D) {n : ℕ} (σ : C → Equiv.Perm (Option (Fin n))) :
    close σ (marked T R) =
      ∑ x : Words C (Option (Fin n)) D,
        R (x none) (shuffle σ x none) *
          ∏ i, T (x (some i)) (shuffle σ x (some i)) := by
  simp only [close,stack,Matrix.of_apply,Fintype.prod_option,marked]

def cut (T : Op C D) (s : CutIndex C) : Module.Dual ℂ (Op C D) where
  toFun R := close s.2 (marked T R)
  map_add' R S := by simp only [close_marked,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c R := by
    simp only [close_marked,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

def adjoint (T : Op C D) : Module.Dual ℂ (Op C D) where
  toFun := pair T
  map_add' R S := by simp only [pair,Matrix.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c R := pair_smul T R c

theorem marked_zero (ht : Balanced T) (R : Op C D) (h : ∀ i, cut T i R = 0) :
    adjoint T R = 0 := by
  let : CompactSpace (Rot D) := compact_rot
  let : MeasurableSpace (Compact C D) := borel _
  let : BorelSpace (Compact C D) := ⟨rfl⟩
  let μ := (Measure.haar : Measure (Compact C D))
  apply marked_moments (μ := μ) ht
  intro n
  have hz := averaged_zero μ (marked (n := n) T R) (fun σ => h ⟨n,σ⟩)
  have e := integrated_overlap μ (fun _ => T) (marked (n := n) T R)
  rw [hz] at e
  simpa only [moment,Fintype.prod_option,marked,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Matrix.zero_apply,zero_mul,mul_zero,Finset.sum_const_zero,mul_comm] using e

theorem adjoint_span (ht : Balanced T) :
    adjoint T ∈ Submodule.span ℂ (Set.range (cut T)) := by
  let W := Submodule.span ℂ (Set.range (cut T))
  change adjoint T ∈ W
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W),
    Submodule.mem_dualAnnihilator]
  intro R hR
  exact marked_zero ht R (fun i => (Submodule.mem_dualCoannihilator R).mp hR (cut T i)
    (Submodule.subset_span (Set.mem_range_self _)))

end Holant.Many
