import Holant.ManyValues
import Holant.SpecializationMatrix

/-! A balanced algebraic representative preserving all cover values. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Filter Specialization

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {T : Op C D}

omit [DecidableEq D] in
theorem tracks_value (T : Op C D) (b : Sheets C) :
    Tracks (b.value T) (fun k => b.value (entry k T)) := by
  simp only [value_formula]
  apply Tracks.sum
  intro x
  apply Tracks.prod
  intro i
  exact Tracks.own _

omit [DecidableEq D] in
theorem tracks_covers (T : Op C D) (ha : ∀ b : Sheets C, IsAlgebraic ℚ (b.value T)) :
    ∀ᶠ k in along, ∀ b : Sheets C, b.value T = b.value (entry k T) := by
  obtain ⟨s,hs⟩ := finite_covers C D
  have h : ∀ᶠ k in along, ∀ b ∈ s, b.value T = b.value (entry k T) := by
    rw [eventually_all_finset]
    exact fun b _ => Tracks.eq (Tracks.const (ha b)) (tracks_value T b) rfl
  exact h.mono fun _ he => (hs _ _).mpr he

omit [Fintype D] in
theorem slot_alg (a : C) (i j : D) (x y : C → D) :
    IsAlgebraic ℚ (slot a (single i j (1:ℂ)) x y) := by
  rw [slot_apply,← mem_algebraicClosure_iff]
  apply mul_mem
  · simp only [Matrix.single_apply]
    split <;> simp only [one_mem,zero_mem]
  apply prod_mem
  intro t _
  simp only [Matrix.one_apply]
  split <;> simp only [one_mem,zero_mem]

theorem tracks_balance (ht : Balanced T) :
    ∀ᶠ k in along, Balanced (entry k T) := by
  suffices h : ∀ᶠ k in along, ∀ a i j,
      stress (entry k T) (slot a (single i j 1)) = 0 from h.mono fun _ hh => of_units hh
  refine eventually_all.mpr fun a => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have split (R N : Op C D) : stress R N = 0 ↔ pair R (N*R) = pair R (R*N) := by
    simp only [stress,pair_eq,mul_sub,trace_sub,sub_eq_zero]
  simp only [split,pair,Matrix.mul_apply]
  apply Tracks.eq _ _ ((split _ _).mp (ht a (single i j 1)))
  · apply Tracks.sum
    intro x
    apply Tracks.sum
    intro y
    apply (Tracks.own _).conj.mul
    apply Tracks.sum
    exact fun z => (Tracks.const (slot_alg a i j x z)).mul (Tracks.own _)
  · apply Tracks.sum
    intro x
    apply Tracks.sum
    intro y
    apply (Tracks.own _).conj.mul
    apply Tracks.sum
    exact fun z => (Tracks.own _).mul (Tracks.const (slot_alg a i j z y))

theorem algebraic_minimum (T : Op C D) (ha : ∀ b : Sheets C, IsAlgebraic ℚ (b.value T)) :
    ∃ U ∈ closure (orbit T), Balanced U ∧ (∀ i j, IsAlgebraic ℚ (U i j)) ∧
      ∀ V ∈ closure (orbit T), normSq U ≤ normSq V := by
  obtain ⟨W,hw,hm⟩ := minimum T
  have hb := balance hw hm
  have hv (b : Sheets C) : IsAlgebraic ℚ (b.value W) := by
    rw [closure_value hw]
    exact ha b
  obtain ⟨k,hk,he⟩ := ((tracks_balance hb).and (tracks_covers W hv)).exists
  obtain ⟨u,hu⟩ := covers_separate hb hk he
  refine ⟨entry k W,?_,hk,entry_alg k W,?_⟩
  · rw [← hu]
    exact turn_in_closure hw u
  · rw [← hu,norm_turn]
    exact hm

end Holant.Many
