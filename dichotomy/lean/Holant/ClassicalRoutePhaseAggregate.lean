import Holant.ChannelFlagPhaseSum

/-! At a common positive power, summing compatible phase directions
adds only a nonzero scalar if all their induced slot actions are
projectively trivial. One distinguished action is therefore preserved. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix Gauge
open scoped Classical

variable {X J : Type} [Fintype X] [DecidableEq X] (U : Rot X) (n : ℕ)

theorem angleGate_commute (a b : X → ℝ) : Commute (angleGate U a) (angleGate U b) := by
  show angleGate U a * angleGate U b = angleGate U b * angleGate U a
  rw [← angleGate_add,← angleGate_add,add_comm]

theorem angleGate_sum_scalar (s : Finset J) (p : J → X → ℝ)
    (h : ∀ j ∈ s, ∃ c : ℂ, c ≠ 0 ∧ angleGate U (p j)^n = c • 1) :
    ∃ c : ℂ,c ≠ 0 ∧ angleGate U (∑ j ∈ s, p j)^n = c • 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp only [Finset.sum_empty,angleGate_zero,one_pow,one_smul]⟩
  | @insert j s hj ih =>
    obtain ⟨c,hc,ec⟩ := h j (Finset.mem_insert_self _ _)
    obtain ⟨d,hd,ed⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    rw [Finset.sum_insert hj,angleGate_add,(angleGate_commute U _ _).mul_pow,ec,ed,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul]

theorem angleGate_sum_line (s : Finset J) (p : J → X → ℝ) (j : J) (hj : j ∈ s)
    (h : ∀ i ∈ s, i ≠ j → ∃ c : ℂ, c ≠ 0 ∧ angleGate U (p i)^n = c • 1) :
    ∃ c : ℂ,c ≠ 0 ∧ angleGate U (∑ i ∈ s, p i)^n = c • angleGate U (p j)^n := by
  obtain ⟨c,hc,he⟩ := angleGate_sum_scalar U n (s.erase j) p
    (fun i hi => h i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi))
  refine ⟨c,hc,?_⟩
  rw [← Finset.sum_erase_add _ _ hj,angleGate_add,(angleGate_commute U _ _).mul_pow,he,
    Matrix.smul_mul,Matrix.one_mul]

end Holant.Channel
