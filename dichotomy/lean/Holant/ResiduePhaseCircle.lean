import Holant.ResiduePhaseIdempotent
/-! Simultaneous reduction at one place and its conjugate produces a
representative on the complex unit circle. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent.Place
open Channel Channel.Filtration.ReplayOp
open scoped Classical
variable {K : Type} [Field K] {v : Place K}

namespace ReadsScalar
variable {z e : ℂ} {a : K}

theorem with_conjugate_one (he : v.ReadsScalar e 1) (hc : v.ReadsScalar (star e) 0)
    (h : v.ReadsScalar z a) (hz : star z ∈ v.A) :
    ∃ w : ℂ,v.ReadsScalar w a ∧ v.ReadsScalar (star w) 1 := by
  have h' : v.ReadsScalar (star z) (v.reduce ⟨_,hz⟩) := self v ⟨_,hz⟩
  refine ⟨e*z+star e,?_,?_⟩
  · simpa only [one_mul,add_zero] using (he.mul h).add hc
  · rw [star_add,star_mul,star_star]
    simpa only [mul_zero,zero_add] using (h'.mul hc).add he

theorem with_conjugate (he : v.ReadsScalar e 1) (hc : v.ReadsScalar (star e) 0)
    (h : v.ReadsScalar z a) : ∃ w : ℂ,v.ReadsScalar w a ∧ v.ReadsScalar (star w) 1 := by
  by_cases hz : star z ∈ v.A
  · exact with_conjugate_one he hc h hz
  by_cases ha : a + 1 = 0
  · have eq : a = -1 := eq_neg_of_add_eq_zero_left ha
    rw [eq]
    exact with_conjugate_one he hc (one v).neg (by simp)
  have inA : star (z + 1)⁻¹ ∈ v.A := by
    rw [star_inv₀,star_add,star_one]
    exact (v.A.mem_or_inv_mem _).resolve_left fun bad =>
      hz (by simpa using v.A.sub_mem bad v.A.one_mem)
  obtain ⟨w,hw,hw'⟩ := with_conjugate_one he hc ((h.add (one v)).inv ha) inA
  refine ⟨w⁻¹-e,?_,?_⟩
  · simpa only [inv_inv,add_sub_cancel_right] using (hw.inv (inv_ne_zero ha)).sub he
  · rw [star_sub,star_inv₀]
    simpa only [inv_one,sub_zero] using (hw'.inv one_ne_zero).sub hc

theorem angle (sep : ∃ u : ℂ,v.ReadsScalar u 1 ∧ v.ReadsScalar (star u) 0)
    (h : v.ReadsScalar z a) (ha : a ≠ 0) : ∃ t : ℝ,v.ReadsScalar (angleUnit t) a := by
  obtain ⟨e,he,hc⟩ := sep
  obtain ⟨w,hw,hw'⟩ := with_conjugate he hc h
  have wn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (hw.nonzero ha)
  have n : ‖w / star w‖ = 1 := by rw [norm_div,norm_star,div_self wn]
  have unit : angleUnit (w / star w).arg = w / star w := by
    simpa only [angleUnit,n,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (w / star w)
  refine ⟨(w / star w).arg,?_⟩
  rw [unit]
  simpa using hw.div hw' one_ne_zero

end ReadsScalar

end Holant.Descent.Place
