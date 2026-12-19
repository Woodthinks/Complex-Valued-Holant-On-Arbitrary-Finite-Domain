import Holant.DescentRational

/-! A normalized rational order on the nonzero algebraic coefficients. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]

namespace Place
open Polynomial
variable (v : Place k) (p : ℕ)

def Has (x : ℂ) (q : ℚ) := v.A.valuation x = v.A.valuation (power p q)

def ord (x : ℂ) := if h : ∃ q, v.Has p x q then Classical.choose h else 0

variable {p} [CharP k p] {x : ℂ}

theorem root_order (hp : p.Prime) (hx : x ≠ 0)
    {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) {i j : ℕ} (hij : i < j)
    (e : v.A.valuation (a * x ^ i) = v.A.valuation (b * x ^ j)) :
    ∃ q, v.Has p x q := by
  obtain ⟨u,hu⟩ := v.rat_val hp a ha
  obtain ⟨w,hw⟩ := v.rat_val hp b hb
  let n := j - i
  have hn : n ≠ 0 := Nat.sub_ne_zero_of_lt hij
  have he : j = i+n := by unfold n; omega
  have hj : v.A.valuation x ^ n = v.A.valuation (power p (u-w)) := by
    rw [he,pow_add,← mul_assoc,mul_right_comm (b : ℂ) (x ^ i),map_mul,map_mul,
      mul_left_inj' ((map_ne_zero v.A.valuation).mpr (pow_ne_zero i hx))] at e
    rw [power_sub,map_div₀,← hu,← hw,e,map_mul,map_pow, mul_div_cancel_left₀]
    exact (_root_.map_ne_zero _).mpr (Rat.cast_ne_zero.mpr hb)
  refine ⟨(u-w) / n,?_⟩
  unfold Has
  apply (pow_left_inj₀ zero_le zero_le hn).mp
  rw [hj,← map_pow,← power_mul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)]

theorem algebraic_has (hp : p.Prime) (hx : x ≠ 0) (h : IsAlgebraic ℚ x) :
    ∃ q, v.Has p x q := by
  obtain ⟨f,hf,he⟩ := h
  rw [aeval_eq_sum_range] at he
  simp only [Rat.smul_def] at he
  have ht : ∃ i ∈ range (f.natDegree+1), (f.coeff i : ℂ) * x^i ≠ 0 :=
    ⟨f.natDegree,mem_range.mpr (Nat.lt_succ_self _),
      mul_ne_zero (Rat.cast_ne_zero.mpr (mt leadingCoeff_eq_zero.mp hf)) (pow_ne_zero _ hx)⟩
  obtain ⟨i,_,j,_,hne,hi,hj,et⟩ := v.tie _ _ he ht
  have ei := Rat.cast_ne_zero.mp (left_ne_zero_of_mul hi)
  have ej := Rat.cast_ne_zero.mp (left_ne_zero_of_mul hj)
  rcases hne.lt_or_gt with l|l
  · exact v.root_order hp hx ei ej l et
  exact v.root_order hp hx ej ei l et.symm

omit [CharP k p] in
theorem value {q : ℚ} (h : v.Has p x q) : v.Has p x (v.ord p x) := by
  have t : ∃ q, v.Has p x q := ⟨q,h⟩
  rw [ord,dite_eq_left t]
  exact Classical.choose_spec t

theorem order (hp : p.Prime) (hx : x ≠ 0) (h : IsAlgebraic ℚ x) :
    v.Has p x (v.ord p x) := by
  obtain ⟨_,hq⟩ := v.algebraic_has hp hx h
  exact v.value hq

theorem unique (hp : p.Prime) {q : ℚ} (h : v.Has p x q) :
    v.ord p x = q :=
  (v.power_strict hp.ne_zero).injective (Eq.trans (Eq.symm (v.value h)) h)

end Place
end Holant.Descent
