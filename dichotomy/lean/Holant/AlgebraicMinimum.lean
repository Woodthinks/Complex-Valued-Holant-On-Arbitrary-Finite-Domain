import Holant.SpecializationFixed
import Holant.FiniteCovers
import Holant.Coordinates

/-!
# An algebraic balanced representative

The original tensor determines finitely many cover values. Specializing
its minimum preserves those values and the balance identities. Separation
by covers puts the resulting algebraic tensor in the same unitary orbit.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Filter Holant.Directed
variable {D : Type} [Fintype D]

def sample (T : Four D) (k : Index) : Four D := fun i => sub k (T i)

omit [Fintype D] in
theorem track_loop (T : Four D) (b : Bool) (a i j t : D) :
    Tracks (loop T b a i j t) (fun k => loop (sample T k) b a i j t) := by
  cases b <;> exact Tracks.own _

theorem balance {T : Four D} (h : Balanced T) :
    ∀ᶠ k in along, Balanced (sample T k) := by
  unfold Directed.Balanced
  refine eventually_all.mpr fun b => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  apply Tracks.eq _ _ (h b i j)
  · apply Tracks.sum
    intro s
    apply Tracks.sum
    intro u
    apply Tracks.sum
    intro v
    exact (track_loop _ _ _ _ _ _).mul (track_loop _ _ _ _ _ _).conj
  · apply Tracks.sum
    intro s
    apply Tracks.sum
    intro u
    apply Tracks.sum
    intro v
    exact (track_loop _ _ _ _ _ _).mul (track_loop _ _ _ _ _ _).conj

theorem cover (T : Four D) (c : Cover) :
    Tracks (c.value T) (fun k => c.value (sample T k)) := by
  unfold Cover.value
  apply Tracks.sum
  intro a
  apply Tracks.sum
  intro b
  apply Tracks.prod
  intro j
  exact Tracks.own _

theorem all_covers (T : Four D) (ha : ∀ c : Cover, IsAlgebraic ℚ (c.value T)) :
    ∀ᶠ k in along, ∀ c : Cover, c.value T = c.value (sample T k) := by
  obtain ⟨s,hs⟩ := Invariant.finite_covers D
  have h : ∀ᶠ k in along, ∀ c ∈ s, c.value T = c.value (sample T k) := by
    rw [eventually_all_finset]
    exact fun c _ => Tracks.eq (Tracks.const (ha c)) (cover T c) rfl
  exact h.mono fun _ he => (hs _ _).mpr he

variable [DecidableEq D] {F : Alphabet D}

theorem algebraic_minimum (T : Four D) (ha : ∀ c : Cover, IsAlgebraic ℚ (c.value T)) :
    ∃ U ∈ closure (Gauge.orbit T), Balanced U ∧ (∀ i, IsAlgebraic ℚ (U i)) ∧
      ∀ V ∈ closure (Gauge.orbit T), Gauge.energy U ≤ Gauge.energy V := by
  obtain ⟨W,hW,hb,hm,_⟩ := Gauge.balanced_exists T
  have hw (c : Cover) : IsAlgebraic ℚ (c.value W) := by
    rw [Gauge.closure_invariant hW]
    exact ha c
  obtain ⟨k,hk,he⟩ := ((balance hb).and (all_covers W hw)).exists
  obtain ⟨g,hg⟩ := (Invariant.covers_separate hb hk).mp he
  refine ⟨sample W k,?_,hk,fun i => algebraic k (W i),?_⟩
  · rw [← hg]
    exact Gauge.act_mem_closure hW _
  · rw [← hg,Gauge.rotate_energy]
    exact hm

theorem gadget_minimum (G : Gadget F) :
    ∃ U ∈ closure (Gauge.orbit G.eval), Balanced U ∧ (∀ i, IsAlgebraic ℚ (U i)) ∧
      ∀ V ∈ closure (Gauge.orbit G.eval), Gauge.energy U ≤ Gauge.energy V := by
  apply algebraic_minimum
  intro c
  rw [← G.partition_expand]
  exact Coordinates.partition_algebraic _

theorem algebraic_failure (hf : ¬ Passes F) :
    ∃ (G : Gadget F) (U : Four D), U ∈ closure (Gauge.orbit G.eval) ∧ Balanced U ∧
      U ≠ 0 ∧ ¬ Ordinary U ∧ ∀ i, IsAlgebraic ℚ (U i) := by
  obtain ⟨G,h⟩ := not_forall.mp hf
  obtain ⟨U,hu,hb,ha,_⟩ := gadget_minimum G
  rw [passes_iff_at hu hb,not_or] at h
  exact ⟨G,U,hu,hb,h.1,h.2,ha⟩

end Holant.Specialization
