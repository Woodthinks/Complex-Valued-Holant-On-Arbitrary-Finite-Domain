import Holant.Specialization
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! Continuation of simple real roots using evaluation at two fixed
endpoints and the intermediate value theorem. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Polynomial Filter
open scoped Topology

theorem endpoints {p : ℝ[X]} {x δ : ℝ} (hp : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0) (hδ : 0 < δ) :
    ∃ a b, x-δ < a ∧ a < b ∧ b < x+δ ∧ p.eval a * p.eval b < 0 := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr (show p.IsRoot x from hp)
  have hq : q.eval x ≠ 0 := by simpa [derivative_mul] using hd
  have h : ∀ᶠ y in 𝓝 x, 0 < q.eval y * q.eval x := by
    have t : Tendsto (fun y => q.eval y * q.eval x) (𝓝 x) (𝓝 (q.eval x * q.eval x)) :=
      q.continuous.continuousAt.tendsto.mul tendsto_const_nhds
    exact t.eventually (lt_mem_nhds (mul_self_pos.mpr hq))
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp h
  let d := min ε δ / 2
  have dp : 0 < d := by unfold d; positivity
  have dε : d < ε := (half_lt_self (lt_min hε hδ)).trans_le (min_le_left _ _)
  have dδ : d < δ := (half_lt_self (lt_min hε hδ)).trans_le (min_le_right _ _)
  have ha := @he (x-d) (by simpa [Real.dist_eq,abs_of_pos dp] using dε)
  have hb := @he (x+d) (by simpa [Real.dist_eq,abs_of_pos dp] using dε)
  have hs : 0 < q.eval (x-d) * q.eval (x+d) := by
    apply pos_of_mul_pos_left _ (mul_self_nonneg (q.eval x))
    rw [mul_mul_mul_comm]
    exact mul_pos ha hb
  refine ⟨x-d,x+d,by linarith,by linarith,by linarith,?_⟩
  simp only [eval_mul,eval_sub,eval_X,eval_C]
  rw [mul_mul_mul_comm]
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) hs

theorem nearby {p : ℝ[X]} {v : ℕ → ℝ[X]} {x : ℝ} (hp : p.eval x = 0)
    (hd : p.derivative.eval x ≠ 0)
    (ht : ∀ y, Tendsto (fun n => (v n).eval y) atTop (𝓝 (p.eval y))) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ y ∈ (v n).roots, dist y x < δ := by
  intro δ hδ
  obtain ⟨a,b,ha,hab,hb,he⟩ := endpoints hp hd hδ
  filter_upwards [((ht a).mul (ht b)).eventually (gt_mem_nhds he)] with n hn
  change (v n).eval a * (v n).eval b < 0 at hn
  have hv : v n ≠ 0 := by intro hz; simp [hz] at hn
  have ex : ∃ y ∈ Set.Icc a b, (v n).eval y = 0 := by
    rcases mul_neg_iff.mp hn with h|h
    · exact intermediate_value_Icc' hab.le (v n).continuous.continuousOn ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc hab.le (v n).continuous.continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨y,⟨ya,yb⟩,hy⟩ := ex
  exact ⟨y,(mem_roots hv).mpr hy,by rw [Real.dist_eq,abs_lt]; constructor <;> linarith⟩

theorem select_roots {v : ℕ → ℝ[X]} {x : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∃ y ∈ (v n).roots, dist y x < δ)
    (ha : ∀ n y, y ∈ (v n).roots → IsAlgebraic ℚ y) :
    ∃ u, Approx x (seq u) ∧ ∀ᶠ n in atTop, (v n).eval (u n) = 0 := by
  classical
  have g (n : ℕ) : ∃ y, IsAlgebraic ℚ y ∧ (∀ z ∈ (v n).roots,
      (v n).eval y = 0 ∧ dist y x ≤ dist z x) := by
    by_cases hn : (v n).roots.toFinset.Nonempty
    · obtain ⟨y,hy,hle⟩ := Finset.exists_min_image _ (fun t => dist t x) hn
      have mem := Multiset.mem_toFinset.mp hy
      exact ⟨y,ha _ _ mem, fun z hz => ⟨isRoot_of_mem_roots mem,
        hle _ (Multiset.mem_toFinset.mpr hz)⟩⟩
    · refine ⟨0,isAlgebraic_zero,fun z hz => ?_⟩
      exact (hn ⟨z,Multiset.mem_toFinset.mpr hz⟩).elim
  choose u alg hu using g
  refine ⟨u,⟨u,rfl,Metric.tendsto_nhds.mpr ?_,alg⟩,?_⟩
  · intro δ hδ
    filter_upwards [h δ hδ] with n hn
    obtain ⟨y,hy,he⟩ := hn
    exact (hu n y hy).2.trans_lt he
  · filter_upwards [h 1 zero_lt_one] with n hn
    obtain ⟨y,hy,_⟩ := hn
    exact (hu n y hy).1

end Holant.Specialization
