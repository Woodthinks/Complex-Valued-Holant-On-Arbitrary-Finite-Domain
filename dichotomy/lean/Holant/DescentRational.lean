import Holant.DescentPlace

/-!
# Rational valuations of roots of polynomials over the rationals

Two terms of maximal absolute value coincide in valuation. Taking their
quotient gives a rational exponent even for ramified specializations.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]

namespace Place
variable (v : Place k) {p : ℕ} [CharP k p]

theorem nat_val (hp : p.Prime) (n : ℕ) (hn : n ≠ 0) :
    ∃ q : ℚ, v.A.valuation (n : ℂ) = v.A.valuation (power p q) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      have hm : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn)
      obtain ⟨q,hq⟩ := ih m (lt_mul_of_one_lt_left hm hp.one_lt) hm.ne'
      refine ⟨1+q,?_⟩
      rw [Nat.cast_mul,power_add,power_one hp.ne_zero,map_mul,map_mul,hq]
    have e : v.reduce (n : v.A) ≠ 0 := by
      rw [map_natCast,Ne,CharP.cast_eq_zero_iff k p]
      exact h
    exact ⟨0,by simpa [power_zero] using
      (v.unit_iff _).mp e⟩

theorem int_val (hp : p.Prime) (n : ℤ) (hn : n ≠ 0) :
    ∃ q : ℚ, v.A.valuation (n : ℂ) = v.A.valuation (power p q) := by
  obtain ⟨q,hq⟩ := v.nat_val hp n.natAbs (Int.natAbs_ne_zero.mpr hn)
  refine ⟨q,?_⟩
  rw [← hq]
  cases n <;> simp
  rename_i a
  rw [show (-1 : ℂ) + -a = -(a + 1 : ℂ) by ring,Valuation.map_neg]

theorem rat_val (hp : p.Prime) (a : ℚ) (ha : a ≠ 0) :
    ∃ q : ℚ, v.A.valuation (a : ℂ) = v.A.valuation (power p q) := by
  obtain ⟨u,hu⟩ := v.int_val hp a.num (by simpa using ha)
  obtain ⟨w,hw⟩ := v.nat_val hp a.den a.den_pos.ne'
  refine ⟨u-w,?_⟩
  rw [Rat.cast_def,power_sub,map_div₀,map_div₀,hu,hw]

omit [CharP k p] in
theorem tie {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ)
    (h0 : ∑ i ∈ s, f i = 0) (hn : ∃ i ∈ s, f i ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ s, i ≠ j ∧ f i ≠ 0 ∧ f j ≠ 0 ∧
      v.A.valuation (f i) = v.A.valuation (f j) := by
  obtain ⟨a,ha,hfa⟩ := hn
  obtain ⟨i,hi,hmax⟩ := exists_max_image s (fun i => v.A.valuation (f i)) ⟨a,ha⟩
  have hp : 0 < v.A.valuation (f i) :=
    (pos_of_ne_zero ((map_ne_zero _).mpr hfa)).trans_le (hmax a ha)
  by_contra hn
  have low : ∀ j ∈ s \ {i}, v.A.valuation (f j) < v.A.valuation (f i) := by
    intro j hj
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
    refine lt_of_le_of_ne (hmax j h1) (fun e => ?_)
    exact hn ⟨i,hi,j,h1,Ne.symm (fun eq => h2 (mem_singleton.mpr eq)),
      (map_ne_zero _).mp hp.ne',(map_ne_zero _).mp (e.trans_ne hp.ne'),e.symm⟩
  have he := v.A.valuation.map_sum_eq_of_lt hi low
  rw [h0,map_zero] at he
  exact hp.ne he

end Place
end Holant.Descent
