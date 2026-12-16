import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A grid on a finite-dimensional orbit. The number of translated
neighbourhoods is controlled even when the action has a stabilizer. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Moments

variable {G I : Type} [Group G] [Fintype I]

structure Grid (q : G → ℝ) (I : Type) [Fintype I] where
  chart : G → I → ℝ
  side : ℕ
  positive : 0 < side
  bound : ∀ g i, 0 ≤ chart g i ∧ chart g i < (side : ℝ)
  compare : ∀ g h, q (h⁻¹*g) ≤ ∑ i, (chart g i - chart h i)^2

namespace Grid
variable {q : G → ℝ} (A : Grid q I) {n : ℕ}

def code (hn : 0 < n) (g : G) (i : I) : Fin (A.side*n) :=
  ⟨⌊A.chart g i * n⌋₊, by
    obtain ⟨h₁,h₂⟩ := A.bound g i
    rw [Nat.floor_lt (by positivity), Nat.cast_mul]
    exact mul_lt_mul_of_pos_right h₂ (by positivity)⟩

theorem narrow (hn : 0 < n) {g h : G} (eq : A.code hn g = A.code hn h) (i : I) :
    A.chart g i - A.chart h i ≤ (1 : ℝ) / n := by
  have h₁ := (A.bound h i).1
  have e : ⌊A.chart g i * n⌋₊ = ⌊A.chart h i * n⌋₊ :=
    congrArg Fin.val (congrFun eq i)
  have u := Nat.lt_floor_add_one (A.chart g i * n)
  rw [e] at u
  have v := Nat.floor_le (show 0 ≤ A.chart h i * n by positivity)
  rw [le_div_iff₀ (by positivity : 0 < (n : ℝ)),sub_mul]
  linarith

theorem close (hn : 0 < n) {g h : G} (eq : A.code hn g = A.code hn h) :
    q (h⁻¹*g) ≤ ((Fintype.card I : ℝ) + 1) / n := by
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hv : (1 : ℝ) / n ≤ 1 := (div_le_self (by norm_num) hp)
  have h₂ (i : I) : (A.chart g i - A.chart h i)^2 ≤ (1 : ℝ)/n := by
    have t := A.narrow hn eq i
    have s := A.narrow hn eq.symm i
    nlinarith [mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr s),
      mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ (1 : ℝ)/n by positivity)]
  refine (A.compare g h).trans ((Finset.sum_le_sum fun i _ => h₂ i).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem centers (hn : 0 < n) :
    ∃ t : (I → Fin (A.side*n)) → G, ∀ g : G, ∃ j,
      q ((t j)⁻¹ * g) ≤ ((Fintype.card I : ℝ)+1) / n := by
  classical
  let t (j : I → Fin (A.side*n)) := if h : ∃ g, A.code hn g = j then h.choose else 1
  refine ⟨t,fun g => ⟨A.code hn g,A.close hn ?_⟩⟩
  have he : ∃ h, A.code hn h = A.code hn g := ⟨g,rfl⟩
  unfold t
  rw [dite_eq_left he]
  exact he.choose_spec.symm

end Grid

end Holant.Moments
