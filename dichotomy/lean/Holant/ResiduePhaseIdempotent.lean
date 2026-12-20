import Holant.ResiduePhaseReduction

/-! A quadratic element separating the chosen place from its complex
conjugate.  The product of the roots is the residue characteristic. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent.Place
open Channel Channel.Filtration.ReplayOp
open scoped Classical
variable {K : Type} [Field K]

theorem phase_separator (v : Place K) {p : ℕ} [CharP K p] (positive : 0 < p) :
    ∃ e : ℂ,v.ReadsScalar e 1 ∧ v.ReadsScalar (star e) 0 := by
  let t := (Real.sqrt (4*p - 1 : ℝ) : ℂ) * Complex.I
  have imaginary : star t = -t := by simp [t]
  have t2 : t^2 = 1 - 4*(p : ℂ) := by
    unfold t
    have pos : (1 : ℝ) ≤ p := by exact_mod_cast positive
    rw [mul_pow,← Complex.ofReal_pow,Real.sq_sqrt (by linarith),Complex.I_sq]
    push_cast
    ring
  let e : ℂ := (1+t)/2
  have conjugate : star e = 1-e := by
    unfold e
    rw [star_div₀,star_add,star_one,imaginary,star_ofNat]
    ring
  have product : e * star e = (p : ℂ) := by
    rw [conjugate]
    unfold e
    linear_combination -t2 / 4
  have mem : e ∈ v.A := by
    rcases v.A.mem_or_inv_mem e with h | h
    · exact h
    have ne : e ≠ 0 := left_ne_zero_of_mul (by rw [product]; exact Nat.cast_ne_zero.mpr positive.ne')
    have eq : star e = e⁻¹ * p := by rw [← product,inv_mul_cancel_left₀ ne]
    have hc : 1 - e ∈ v.A := by rw [← conjugate,eq]; exact mul_mem h (by simp)
    have hz : 1-(1-e) ∈ v.A := sub_mem v.A.one_mem hc
    rwa [sub_sub_cancel] at hz
  let r := v.reduce ⟨e,mem⟩
  have read : v.ReadsScalar e r := ReadsScalar.self v ⟨_,mem⟩
  have peer : v.ReadsScalar (star e) (1-r) := by rw [conjugate]; exact (ReadsScalar.one v).sub read
  have zero : r * (1-r) = 0 := by
    apply (read.mul peer).functional
    rw [product]
    exact ⟨p,map_natCast _ _,by rw [map_natCast,CharP.cast_eq_zero]⟩
  rcases mul_eq_zero.mp zero with h | h
  · exact ⟨star e,by simpa [h] using peer,by rw [star_star]; simpa [h] using read⟩
  · exact ⟨e,by rwa [← sub_eq_zero.mp h] at read,by rwa [h] at peer⟩

end Holant.Descent.Place
