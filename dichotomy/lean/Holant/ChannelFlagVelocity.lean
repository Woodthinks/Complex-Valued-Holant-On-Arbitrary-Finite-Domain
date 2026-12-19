import Holant.ChannelFlagTilt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Variations along an edge

Entrywise real derivatives allow a product rule for square matrices
without changing the representation of the operator space.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel.Mixing Channel.Corners Gauge 
open Channel (powerAt)

section Path
variable {X : Type} {f g : ℝ → M X} {A B : M X}

def Velocity (f : ℝ → M X) (A : M X) : Prop :=
  ∀ x y, HasDerivAt (fun t => f t x y) (A x y) 0

theorem Velocity.const (A : M X) : Velocity (fun _ => A) 0 :=
  fun _ _ => hasDerivAt_const _ _

variable [Fintype X]

theorem Velocity.mul (hf : Velocity f A) (hg : Velocity g B) :
    Velocity (fun t => f t * g t) (A * g 0 + f 0 * B) := by
  intro x y
  simp only [Matrix.mul_apply,Matrix.add_apply,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hf x i).fun_mul (hg i y)

theorem Velocity.norm (hf : Velocity f A) :
    HasDerivAt (fun t => normSq (f t)) (2 * (pair (f 0) A).re) 0 := by
  simp only [normSq,pair,Complex.re_sum,Finset.mul_sum]
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
  rw [mul_comm (star _)]
  exact normSq_deriv (hf i j)
end Path

omit [Fintype D] in
theorem Velocity.lift {f : ℝ → M D} {A : M D} (hf : Velocity f A) (a : C) :
    Velocity (fun t => slot a (f t)) (slot a A) := by
  intro x y
  simp only [slot_apply]
  exact (hf (x a) (y a)).mul_const _

theorem tilt_velocity (V : Rot D) (q : D → ℝ) :
    Velocity (tilt V q) (realRotate V q) := by
  intro x y
  have entry (w : D → ℂ) : rotateDiagonal V w x y =
      ∑ i, V.val x i * w i * V.valᴴ i y := by
    rw [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  simp only [tilt,realRotate,entry]
  refine HasDerivAt.fun_sum fun i _ => ?_
  have h : HasDerivAt (fun t : ℝ => Real.exp (t*q i)) (q i) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (q i)).exp
  exact (h.ofReal_comp.const_mul (V.val x i)).mul_const _

theorem tilt_neg_velocity (V : Rot D) (q : D → ℝ) :
    Velocity (fun t => tilt V q (-t)) (-(realRotate V q)) := by
  have he : (fun t => tilt V q (-t)) = tilt V (-q) := by
    funext t
    simp only [tilt,Pi.neg_apply,neg_mul,mul_neg]
  have hr : realRotate V (-q) = -(realRotate V q) := by
    unfold realRotate
    rw [← zero_sub (rotateDiagonal _ _),← rotateDiagonal_zero V,← rotateDiagonal_sub]
    simp
    rfl
  rw [he,← hr]
  exact tilt_velocity _ _

theorem variation (V : Rot D) (q : D → ℝ) (U : Many.Op C D) (a : C) :
    HasDerivAt (fun t => normSq (slot a (tilt V q t) * U * slot a (tilt V q (-t))))
      (2 * (stress U (slot a (realRotate V q))).re) 0 := by
  have hd := ((((tilt_velocity V q).lift a).mul (.const U)).mul
    ((tilt_neg_velocity V q).lift a)).norm
  have he (A : M D) : slot a (-A) = -slot a A := map_neg (localMap a) _
  simpa only [neg_zero,tilt_zero,slot_one,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,
    add_zero,he,Matrix.mul_neg,sub_eq_add_neg,stress] using hd

end Holant.Many.Restart