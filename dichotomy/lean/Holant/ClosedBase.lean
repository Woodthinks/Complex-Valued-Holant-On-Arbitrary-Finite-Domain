import Holant.Representative

/-! The ordinary test descends to orbit closures and is closed in the
usual topology. This holds even for limits of varying input tensors. -/

set_option autoImplicit false
noncomputable section
namespace Holant

open Filter Topology _root_.Holant.Directed
namespace Gauge

variable {D : Type} [Fintype D] [DecidableEq D] {T U : Four D}

theorem balanced_closed (D : Type) [Fintype D] [DecidableEq D] :
    IsClosed {T : Four D | Balanced T} := by
  have eq : {T : Four D | Balanced T} =
      ⋂ g : Bool → Gauge D, {T | energy T ≤ energy (act g T)} := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    refine ⟨fun h g => min_on_orbit h g, fun h => (balanced_iff_minimal x).mpr ?_⟩
    apply closure_minimal (t := {V | energy x ≤ energy V}) _ (isClosed_le continuous_const energy_continuous)
    rintro _ ⟨g,rfl⟩
    exact h g
  rw [eq]
  exact isClosed_iInter fun g => isClosed_le energy_continuous (energy_continuous.comp (act_continuous g))

def minimizer (T : Four D) : Four D := (minimum_exists T).choose

theorem minimizer_mem (T : Four D) : minimizer T ∈ closure (orbit T) :=
  (minimum_exists T).choose_spec.1

theorem minimizer_le (T : Four D) (U : Four D) (h : U ∈ closure (orbit T)) :
    energy (minimizer T) ≤ energy U :=
  (minimum_exists T).choose_spec.2 U h

theorem minimizer_balanced (T : Four D) : Balanced (minimizer T) :=
  minimum_balanced (minimizer_mem T) (minimizer_le T)

theorem minimizer_related (h : (T,U) ∈ closure (related D)) :
    ∃ u, rotate u (minimizer T) = minimizer U :=
  limit_rotation (minimizer_balanced T) (minimizer_balanced U)
    (limits_related h (minimizer_mem T) (minimizer_mem U))

theorem rel_mem (h : U ∈ closure (orbit T)) : (T,U) ∈ closure (related D) :=
  orbit_related (mem_closure T) h

theorem minimizer_subsequence {s : ℕ → Four D} (h : Tendsto s atTop (𝓝 T)) :
    ∃ (φ : ℕ → ℕ) (u : Bool → Rot D), StrictMono φ ∧
      Tendsto (fun n => minimizer (s (φ n))) atTop (𝓝 (rotate u (minimizer T))) := by
  obtain ⟨M,hM⟩ := ((energy_continuous.tendsto T).comp h).bddAbove_range
  have hle (n : ℕ) : minimizer (s n) ∈ {V | energy V ≤ M} :=
    (minimizer_le _ _ (mem_closure _)).trans (hM (Set.mem_range_self n))
  obtain ⟨v,_,φ,hφ,hv⟩ := (energy_sublevel_compact M).tendsto_subseq hle
  have b : Balanced v := (balanced_closed D).mem_of_tendsto hv
    (.of_forall fun _ => minimizer_balanced _)
  have t : (T,v) ∈ closure (related D) :=
    isClosed_closure.mem_of_tendsto ((h.comp hφ.tendsto_atTop).prodMk_nhds hv)
      (.of_forall fun _ => rel_mem (minimizer_mem _))
  obtain ⟨u,hu⟩ := limit_rotation (minimizer_balanced T) b
    (limits_related t (minimizer_mem T) (mem_closure v))
  exact ⟨φ,u,hφ,hu.symm ▸ hv⟩

end Gauge

namespace Directed
open Gauge
variable {D : Type} [Fintype D] [DecidableEq D] {T U : Four D}

theorem passes_minimizer (T : Four D) :
    PassesBase T ↔ minimizer T = 0 ∨ Ordinary (minimizer T) :=
  passes_iff_at (minimizer_mem T) (minimizer_balanced T)

theorem rotate_zero_iff (u : Bool → Rot D) (T : Four D) :
    rotate u T = 0 ↔ T = 0 := by
  rw [← energy_eq_zero_iff, rotate_energy, energy_eq_zero_iff]

theorem passes_related (h : (T,U) ∈ closure (related D)) :
    PassesBase T ↔ PassesBase U := by
  obtain ⟨u,hu⟩ := minimizer_related h
  rw [passes_minimizer T, passes_minimizer U, ← hu, ordinary_rotate_iff, rotate_zero_iff]

theorem passes_on_closure (h : U ∈ closure (orbit T)) :
    PassesBase T ↔ PassesBase U := passes_related (rel_mem h)

theorem passes_closed (D : Type) [Fintype D] [DecidableEq D] :
    IsClosed {T : Four D | PassesBase T} := by
  refine IsSeqClosed.isClosed fun s t hs ht => ?_
  obtain ⟨φ,u,_,h⟩ := minimizer_subsequence ht
  have hc : IsClosed {x : Four D | x = 0 ∨ Ordinary x} :=
    (isClosed_eq continuous_id continuous_const).union (ordinary_closed D)
  have he : rotate u (minimizer t) = 0 ∨ Ordinary (rotate u (minimizer t)) :=
    hc.mem_of_tendsto h (.of_forall fun n => (passes_minimizer _).mp (hs (φ n)))
  rw [ordinary_rotate_iff, rotate_zero_iff] at he
  exact (passes_minimizer t).mpr he

theorem passes_limit {S : Set (Four D)} (h : ∀ t ∈ S, PassesBase t) (hT : T ∈ closure S) :
    PassesBase T :=
  closure_minimal (show S ⊆ {x : Four D | PassesBase x} from h) (passes_closed D) hT

theorem open_failure (D : Type) [Fintype D] [DecidableEq D] :
    IsOpen {T : Four D | ¬PassesBase T} :=
  (passes_closed D).isOpen_compl

end Directed
end Holant
