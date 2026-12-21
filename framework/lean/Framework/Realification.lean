import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The interleaved real table and its exact two-entry inverse. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Realification
open scoped ComplexConjugate

def twist (s : Bool) : ℂ ≃+* ℂ := if s then starRingAut else RingEquiv.refl _

@[simp] theorem plus (z : ℂ) : twist false z = z := rfl
@[simp] theorem minus (z : ℂ) : twist true z = conj z := rfl
theorem flip (s : Bool) (z : ℂ) : twist (!s) z = conj (twist s z) := by
  cases s <;> simp

def v (s b : Bool) : ℂ :=
  twist s ((if b then Complex.I else 1) / (Real.sqrt 2 : ℂ))

theorem sqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by simp

theorem sqrt_sq : (Real.sqrt 2 : ℂ)^2 = 2 := by
  rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

variable {P D : Type} [Fintype P]

def rho (f : (P → D) → ℂ) (w : P → D × Bool) : ℝ :=
  2 * (f (fun p => (w p).1) * ∏ p, v false (w p).2).re

theorem expansion (f : (P → D) → ℂ) (w : P → D × Bool) :
    (rho f w : ℂ) = ∑ s : Bool, twist s (f (fun p => (w p).1)) *
      ∏ p, v s (w p).2 := by
  rw [rho,← Complex.add_conj,Fintype.sum_bool,add_comm]
  simp only [v,plus,minus,map_mul,map_prod]

def word (x : P → D) (b : P → Bool) : P → D × Bool := fun p => (x p,b p)

def decode [DecidableEq P] (i : P) (h : (P → D × Bool) → ℝ) (x : P → D) : ℂ :=
  (Real.sqrt 2 : ℂ)^Fintype.card P / 2 *
    ((h (word x (fun _ => false)) : ℂ) -
      (h (word x (fun p => decide (p=i))) : ℂ) * Complex.I)

theorem all_zero (f : (P → D) → ℂ) (x : P → D) :
    rho f (word x (fun _ => false)) =
      2 * (f x).re / (Real.sqrt 2)^Fintype.card P := by
  simp only [rho,word,v,plus,Bool.false_eq_true, ↓reduceIte,
    Finset.prod_const,Finset.card_univ,div_pow,one_pow,mul_one_div,
    ← Complex.ofReal_pow,Complex.div_ofReal_re,mul_div_assoc]

variable [DecidableEq P]

theorem one_bit (i : P) (f : (P → D) → ℂ) (x : P → D) :
    rho f (word x (fun p => decide (p=i))) =
      2 * (-(f x).im) / (Real.sqrt 2)^Fintype.card P := by
  simp only [rho,word,v,plus,decide_eq_true_eq,Finset.prod_div_distrib,
    Finset.prod_ite_eq',Finset.mem_univ, ↓reduceIte,Finset.prod_const,Finset.card_univ,
    ← mul_div_assoc,← Complex.ofReal_pow,Complex.div_ofReal_re,Complex.mul_I_re]

theorem inverse (i : P) (f : (P → D) → ℂ) : decode i (rho f) = f := by
  funext x
  rw [decode,all_zero,one_bit]
  push_cast
  conv => rhs; rw [← Complex.re_add_im (f x)]
  have h := sqrt_ne
  field_simp
  ring

theorem image_iff (i : P) (h : (P → D × Bool) → ℝ) :
    (∃ f, rho f = h) ↔ rho (decode i h) = h := by
  constructor
  · rintro ⟨f,rfl⟩
    rw [inverse]
  · exact fun e => ⟨_,e⟩

theorem tagged (i : P) (f : (P → D) → ℂ) {α : ℂ} (ha : α ≠ 0) :
    (fun x => decode i (rho (fun y => α*f y)) x / α) = f := by
  rw [inverse]
  funext x
  exact mul_div_cancel_left₀ _ ha

end Holant.Framework.Realification
