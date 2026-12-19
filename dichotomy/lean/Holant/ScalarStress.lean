import Holant.ManyVertex
import Holant.ManyRho

/-! Opposite densities need only agree projectively. Taking the
trace cancels their scale before the balance test. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Many
open Matrix Function Pauli Pauli.Change Select Finset
open scoped Classical
variable {C D W : Type} {I : W → Type} [Fintype C] [DecidableEq C]
    [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
    [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]

theorem balance_by_pair {T : Op C D} (h : ∀ a i j, rho (flat T) (a,false) i j =
    rho (flat T) (a,true) j i) : Balanced T := by
  apply of_units
  intro a i j
  have e := h a i j
  rw [one_formula,one_formula] at e
  conv_lhs at e => rw [← separate.sum_comp]
  conv_rhs at e => rw [← separate.sum_comp]
  simp only [Fintype.sum_prod_type,separate_left,separate_right] at e
  simp only [stress,pair,Matrix.sub_apply,mul_sub,Finset.sum_sub_distrib,sub_eq_zero,
    slot_left,slot_right,mul_ite,mul_zero]
  apply star_injective
  simp only [star_sum,apply_ite star,star_mul,star_star,star_zero]
  simp only [flat,mul_comm (star _)] at e ⊢
  exact e

theorem select_trace (f : (C → D) → ℂ) (i : C) :
    trace (rho f i) = ∑ x, f x * star (f x) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,one_formula]
  rw [sum_comm]
  simp

theorem balance_by_rays {T : Op C D} (hn : T ≠ 0)
    (h : ∀ a, ∃ c : ℂ, (rho (flat T) (a,true))ᵀ = c • rho (flat T) (a,false)) :
    Balanced T := by
  apply balance_by_pair
  intro a i j
  obtain ⟨c,hc⟩ := h a
  have he := congrArg Matrix.trace hc
  rw [trace_transpose,trace_smul,select_trace,select_trace,smul_eq_mul] at he
  have hm : ∑ x, flat T x * star (flat T x) ≠ 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp (flat_ne hn)
    simp only [Complex.star_def,Complex.mul_conj,← Complex.ofReal_sum,ne_eq,Complex.ofReal_eq_zero]
    exact (sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨x,mem_univ _,Complex.normSq_pos.mpr hx⟩).ne'
  have ho : c = 1 := mul_right_cancel₀ hm (he.symm.trans (one_mul _).symm)
  rw [ho,one_smul] at hc
  exact congrArg (fun M => M i j) hc.symm

end Holant.Many
