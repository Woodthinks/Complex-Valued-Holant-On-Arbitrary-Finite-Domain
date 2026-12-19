import Holant.ManyNorm
import Holant.SpecializationMatrix

/-! A nonzero limit of pure products has explicit local factors.
The formulas are defined over the field of the limiting array. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Product
open Function

variable {I : Type} {B : I → Type} [DecidableEq I]
abbrev Tuple (B : I → Type) := ∀ i, B i

def Cross (f : Tuple B → ℂ) : Prop :=
  ∀ (a b : Tuple B) (i : I), f (update a i (b i)) * f (update b i (a i)) = f a * f b

theorem closed : IsClosed {f : Tuple B → ℂ | Cross f} := by
  simp only [Cross,Set.ofPred_forall]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun i =>
    isClosed_eq ?_ ?_
  · exact (continuous_apply (update a i (b i))).mul (continuous_apply (update b i (a i)))
  · exact (continuous_apply a).mul (continuous_apply b)

variable [Fintype I]

theorem factors (g : ∀ i, B i → ℂ) : Cross (fun x : Tuple B => ∏ i, g i (x i)) := by
  intro a b i
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [update_self,update_self,mul_comm]
  · rw [update_of_ne h,update_of_ne h]

def factor (f : Tuple B → ℂ) (a : Tuple B) (i : I) (z : B i) := f (update a i z) / f a

theorem decompose {f : Tuple B → ℂ} (h : Cross f) {a : Tuple B} (ha : f a ≠ 0)
    (x : Tuple B) : f x = f a * ∏ i, factor f a i (x i) := by
  let w := fun s : Finset I => fun i => if i ∈ s then x i else a i
  have e (s : Finset I) : f (w s) = f a * ∏ i ∈ s, factor f a i (x i) := by
    induction s using Finset.induction_on with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hup : update (w (insert i s)) i (a i) = w s := by
        funext j
        by_cases hji : j = i
        · subst j
          simp [w,hi]
        simp [w,hji]
      have hc := h a (w (insert i s)) i
      rw [hup, show w (insert i s) i = x i by simp [w]] at hc
      rw [Finset.prod_insert hi,mul_comm (factor _ _ _ _),← mul_assoc,← ih,factor,
        ← mul_div_assoc,mul_comm (f (w s)),hc,mul_comm (f a),mul_div_cancel_right₀ _ ha]
  simpa [w] using e Finset.univ

omit [Fintype I] in
theorem factor_ne {f : Tuple B → ℂ} {a : Tuple B} (ha : f a ≠ 0) (i : I) :
    factor f a i ≠ 0 := by
  intro hz
  have he := congrFun hz (a i)
  simp [factor,ha] at he

omit [Fintype I] in
theorem factors_alg {f : Tuple B → ℂ} (h : ∀ x, IsAlgebraic ℚ (f x)) (a : Tuple B)
    (i : I) (x : B i) : IsAlgebraic ℚ (factor f a i x)  := by
  rw [← mem_algebraicClosure_iff]
  exact div_mem (mem_algebraicClosure_iff.mpr (h _)) (mem_algebraicClosure_iff.mpr (h _))

end Holant.Many.Product
