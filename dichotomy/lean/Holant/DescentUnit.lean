import Holant.DescentOrder

/-! Initial forms, units and vanishing entries. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]

variable {p : ℕ}

theorem power_neg (p : ℕ) (q : ℚ) : power p (-q) = (power p q)⁻¹ := by
  simpa [power_zero] using power_sub p 0 q

theorem power_sum {ι : Type} (p : ℕ) (s : Finset ι) (f : ι → ℚ) :
    power p (∑ i ∈ s, f i) = ∏ i ∈ s, power p (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [power_zero]
  | insert a s ha ih => rw [sum_insert ha,prod_insert ha,power_add,ih]

namespace Place

variable {v : Place k} {x y : ℂ} {q r : ℚ}

theorem Has.mul (h : v.Has p x q) (g : v.Has p y r) : v.Has p (x*y) (q+r) := by
  unfold Has at *
  rw [power_add,map_mul,map_mul,h,g]

theorem Has.div (h : v.Has p x q) (g : v.Has p y r) : v.Has p (x/y) (q-r) := by
  unfold Has at *
  rw [power_sub,map_div₀,map_div₀,h,g]

theorem Has.inv (h : v.Has p x q) : v.Has p x⁻¹ (-q) := by
  unfold Has at *
  rw [power_neg,map_inv₀,map_inv₀,h]

theorem Has.prod {ι : Type} {f : ι → ℂ} {s : Finset ι} {w : ι → ℚ}
    (h : ∀ i ∈ s, v.Has p (f i) (w i)) :
    v.Has p (∏ i ∈ s, f i) (∑ i ∈ s, w i) := by
  unfold Has at *
  rw [power_sum,map_prod,map_prod]
  exact prod_congr rfl h

theorem Has.unit (h : v.Has p x q) : v.A.valuation (x / power p q) = 1 := by
  unfold Has at h
  rw [map_div₀,h,div_self ((map_ne_zero _).mpr (power_ne _ _))]

variable [CharP k p]

theorem Has.integral (hp : p.Prime) (h : v.Has p x q) :
    x ∈ v.A ↔ 0 ≤ q := by
  rw [← v.A.valuation_le_one_iff]
  have e := (v.power_strict hp.ne_zero).le_iff_ge (a := q) (b := 0)
  unfold Has at h
  simpa only [power_zero,map_one,← h] using e

theorem Has.vanishes (hp : p.Prime) {x : v.A} (h : v.Has p x q) :
    v.reduce x = 0 ↔ 0 < q := by
  rw [v.vanishes_iff]
  have e := (v.power_strict hp.ne_zero).lt_iff_gt (a := q) (b := 0)
  unfold Has at h
  simpa only [power_zero,map_one,← h] using e

omit [CharP k p] in
theorem Has.factor (h : v.Has p x q) :
    ∃ u : v.A, v.reduce u ≠ 0 ∧ x = power p q * u := by
  have hx := h.unit
  let u : v.A := ⟨_,(v.A.valuation_le_one_iff _).mp hx.le⟩
  exact ⟨u,(v.unit_iff _).mpr hx,(mul_div_cancel₀ _ (power_ne _ _)).symm⟩

end Place
end Holant.Descent
