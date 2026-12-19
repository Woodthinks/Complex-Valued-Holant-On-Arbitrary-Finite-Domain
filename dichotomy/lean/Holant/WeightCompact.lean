import Holant.WeightTilt
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! Coercivity of the finite exponential-family fitting objective. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

open Real

def cost (p q x : ℝ) := p * exp x - q * x

def allowance (p q : ℝ) :=
  max (2*q * (log (2*q/p) - 1)) (q/2 * (log (q/2/p) - 1))

theorem line_bound {p r : ℝ} (hp : 0 < p) (hr : 0 < r) (x : ℝ) :
    r * x ≤ p * exp x + r * (log (r / p) - 1) := by
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x - log (r/p))) hr.le
  have e : r * exp (x - log (r/p)) = p * exp x := by
    rw [Real.exp_sub,Real.exp_log (div_pos hr hp)]
    field_simp
  rw [e] at b
  linarith

theorem cost_bound {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (x : ℝ) :
    q/2 * |x| ≤ cost p q x + allowance p q := by
  unfold cost allowance
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e]
    apply le_trans _ (add_le_add le_rfl (le_max_left _ _))
    have h := line_bound hp (show 0 < 2*q by positivity) x
    nlinarith
  rw [abs_of_nonpos e]
  apply le_trans _ (add_le_add le_rfl (le_max_right _ _))
  have h := line_bound hp (show 0 < q/2 by positivity) x
  linarith

def objective (p q z : X → ℝ) := ∑ x, cost (p x) (q x) (z x)

theorem objective_continuous (p q : X → ℝ) : Continuous (objective p q) := by
  unfold objective cost
  fun_prop

variable {p q : X → ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
include hp hq

theorem objective_bound (z : X → ℝ) (x : X) :
    q x / 2 * |z x| ≤ objective p q z + ∑ y, allowance (p y) (q y) := by
  rw [objective,← sum_add_distrib]
  refine (cost_bound (hp x) (hq x) (z x)).trans ?_
  apply single_le_sum _ (mem_univ x)
  intro y _
  exact (mul_nonneg (half_pos (hq y)).le (abs_nonneg _)).trans (cost_bound (hp y) (hq y) _)

theorem minimum (V : Submodule ℝ (X → ℝ)) :
    ∃ z ∈ V, ∀ w ∈ V, objective p q z ≤ objective p q w := by
  let f := objective p q
  let C := ∑ x, allowance (p x) (q x)
  let b := fun x => (f 0 + C) / (q x / 2)
  let A : Set (X → ℝ) := (V : Set (X → ℝ)) ∩ {w | f w ≤ f 0}
  have hc : IsClosed A :=
    V.closed_of_finiteDimensional.inter (isClosed_le (objective_continuous p q) continuous_const)
  have ha : A ⊆ Set.Icc (-b) b := by
    intro z hz
    have he (x : X) : |z x| ≤ b x := by
      apply (le_div_iff₀ (half_pos (hq x))).mpr
      rw [mul_comm]
      exact (objective_bound hp hq z x).trans (add_le_add hz.2 le_rfl)
    exact ⟨fun x => (abs_le.mp (he x)).1,fun x => (abs_le.mp (he x)).2⟩
  have hk : IsCompact A := isCompact_Icc.of_isClosed_subset hc ha
  have hz : (0 : X → ℝ) ∈ A := ⟨V.zero_mem,show f 0 ≤ f 0 from le_rfl⟩
  obtain ⟨z,hez,hz'⟩ := hk.exists_isMinOn ⟨0,hz⟩ (objective_continuous p q).continuousOn
  refine ⟨z,hez.1,fun w hw => ?_⟩
  rcases le_total (f w) (f 0) with he|he
  · exact hz' ⟨hw,he⟩
  exact (hz' hz).trans he

end Holant.Weight
