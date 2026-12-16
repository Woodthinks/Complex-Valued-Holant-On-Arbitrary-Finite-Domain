import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Ring

/-!
# Elementary gauge variations

The Boolean parameter records whether the matrix unit is diagonal.
For a diagonal unit the inverse uses a scalar denominator. For a
square-zero unit it is a linear polynomial. Both derivatives at zero
agree, which gives a single first-variation identity for squared norm.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace Holant.Gauge

def correction (e : Bool) (z : ℂ) (t : ℝ) : ℂ :=
  -((t : ℂ)*z) / (1 + (if e then (t:ℂ)*z else 0))

@[simp] theorem correction_zero (e : Bool) (z : ℂ) : correction e z 0 = 0 := by
  simp [correction]

theorem correction_law (e : Bool) (z : ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, (t:ℂ)*z + correction e z t +
      (if e then ((t:ℂ)*z)*correction e z t else 0) = 0 := by
  cases e with
  | false => simp [correction]
  | true =>
    have hc : ContinuousAt (fun t : ℝ => (1:ℂ) + (t:ℂ)*z) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    filter_upwards [hc.eventually_ne (y := 0) (by simp)] with t ht
    have hi : correction true z t * (1 + (t:ℂ)*z) = -((t:ℂ)*z) := by
      exact div_mul_cancel₀ _ ht
    simp only [ite_true]
    calc
      _ = (t:ℂ)*z + correction true z t * (1 + (t:ℂ)*z) := by ring
      _ = 0 := by rw [hi,add_neg_cancel]

theorem linear_deriv (z : ℂ) :
    HasDerivAt (fun t : ℝ => (t:ℂ)*z) z 0 := by
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  simpa only [one_mul] using h.mul_const z

theorem correction_deriv (e : Bool) (z : ℂ) :
    HasDerivAt (correction e z) (-z) 0 := by
  have h := linear_deriv z
  cases e with
  | false =>
    unfold correction
    simp only [Bool.false_eq_true,ite_false,add_zero,div_one]
    exact h.neg
  | true =>
    have hn : HasDerivAt (fun t : ℝ => -((t:ℂ)*z)) (-z) 0 := h.neg
    unfold correction
    simpa using! hn.fun_div (h.const_add 1) (by simp)

/-- First variation of the complex squared norm along an arbitrary
real differentiable path. -/
theorem normSq_deriv {f : ℝ → ℂ} {u : ℂ} {x : ℝ} (h : HasDerivAt f u x) :
    HasDerivAt (fun t => Complex.normSq (f t)) (2 * (u * star (f x)).re) x := by
  have hr : HasDerivAt (fun t => (f t).re) u.re x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h
  have hi : HasDerivAt (fun t => (f t).im) u.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h
  have he : 2 * (u * star (f x)).re = u.re * (f x).re + (f x).re * u.re +
      (u.im * (f x).im + (f x).im * u.im) := by
    simp only [Complex.mul_re,Complex.star_def,Complex.conj_re,Complex.conj_im]
    ring
  rw [he]
  exact (hr.fun_mul hr).add (hi.fun_mul hi)

theorem tangent (e : Bool) (z A B C D : ℂ) :
    HasDerivAt (fun t : ℝ => Complex.normSq
      (A + ((t:ℂ)*z)*B + correction e z t*C + (((t:ℂ)*z)*correction e z t)*D))
      (2 * (z * ((B-C)*star A)).re) 0 := by
  have h := linear_deriv z
  have k := correction_deriv e z
  have v := ((h.mul_const B).const_add A).add (k.mul_const C)
  have d := v.add ((h.fun_mul k).mul_const D)
  have hd := normSq_deriv d
  simp only [Pi.add_apply,correction_zero,Complex.ofReal_zero,zero_mul,mul_zero,add_zero] at hd
  rw [show z * ((B-C)*star A) = (z*B + -z*C) * star A by ring]
  exact hd


end Holant.Gauge
