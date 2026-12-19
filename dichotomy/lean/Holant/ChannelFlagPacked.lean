import Holant.ChannelFlagGrade

/-!
# The packed tensor over an arbitrary field

All primary and dual coordinates are kept as separate arguments.
A basis change acts on the two occurrences of an edge by a matrix
and its inverse transpose.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


abbrev Word (C D : Type) := C × Bool → D
abbrev Tensor (K C D : Type) := Word C D → K

open Physical (Group)

def kernel (g : Group K C D) (x y : Word C D) :=
  ∏ i, Fiber.entry (g i.1) i.2 (x i) (y i)

def act (g : Group K C D) (f : Tensor K C D) (x : Word C D) :=
  ∑ y, kernel g x y * f y

def weight (w : C → D → ℝ) (x : Word C D) :=
  ∑ i, signed i.2 (w i.1 (x i))

def Safe (f : Tensor K C D) (w : C → D → ℝ) :=
  ∀ x, f x ≠ 0 → weight w x ≤ 0

def Fixed (f : Tensor K C D) (w : C → D → ℝ) :=
  ∀ x, f x ≠ 0 → weight w x = 0

def grade (f : Tensor K C D) (w : C → D → ℝ) : Tensor K C D :=
  fun x => if weight w x = 0 then f x else 0

def Terminal (p : C → D → D) (f : Tensor K C D) :=
  ∀ g : Group K C D, Physical.Respects p g →
    ∀ w, Safe (act g f) w → Physical.Scalar p w ∧ Fixed (act g f) w

def Graded (p : C → D → D) (f : Tensor K C D) :=
  ∃ z, Physical.Separates p z ∧ Fixed f z

def Orbit (f h : Tensor K C D) := ∃ g, act g f = h

def Closed (f : Tensor K C D) :=
  ∀ (g : Group K C D) (w : C → D → ℝ), Safe (act g f) w → Orbit f (grade (act g f) w)

omit [Fintype C] [DecidableEq C] in
theorem entry_mul (g h : (Matrix D D K)ˣ) (a : Bool) (i j : D) :
    Fiber.entry (g*h) a i j = ∑ k, Fiber.entry g a i k * Fiber.entry h a k j := by
  cases a
  · change (g.val * h.val) i j = ∑ k, g.val i k * h.val k j
    rw [Matrix.mul_apply]
  · change (h.inv * g.inv) j i = ∑ k, g.inv k i * h.inv j k
    simp only [Matrix.mul_apply,mul_comm]

theorem kernel_mul (g h : Group K C D) (x y : Word C D) :
    kernel (g*h) x y = ∑ z, kernel g x z * kernel h z y := by
  simp only [kernel,Pi.mul_apply,entry_mul,← prod_mul_distrib]
  rw [Fintype.prod_sum]

theorem act_mul (g h : Group K C D) (f : Tensor K C D) :
    act (g*h) f = act g (act h f) := by
  funext x
  simp only [act,kernel_mul,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem act_one (f : Tensor K C D) : act 1 f = f := by
  funext x
  rw [act,sum_eq_single_of_mem x (mem_univ _)]
  · simp [kernel,Fiber.entry]
  · intro y _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ i) (by simp [Fiber.entry,hi,hi.symm])) _

theorem acts_zero (g : Group K C D) : act g 0 = 0 := by
  funext x
  simp [act]

theorem act_ne {f : Tensor K C D} (g : Group K C D) (hf : f ≠ 0) : act g f ≠ 0 := by
  intro h
  have hc := congrArg (act g⁻¹) h
  rw [← act_mul,inv_mul_cancel,act_one,acts_zero] at hc
  contradiction

theorem Orbit.refl (f : Tensor K C D) : Orbit f f := ⟨1,act_one f⟩

theorem Orbit.trans {f h t : Tensor K C D} (a : Orbit f h) (b : Orbit h t) : Orbit f t := by
  obtain ⟨g,rfl⟩ := a
  obtain ⟨u,rfl⟩ := b
  exact ⟨u*g,act_mul _ _ _⟩

theorem Orbit.symm {f h : Tensor K C D} (a : Orbit f h) : Orbit h f := by
  obtain ⟨g,rfl⟩ := a
  exact ⟨g⁻¹,by rw [← act_mul,inv_mul_cancel,act_one]⟩


end Packed

end Holant.Channel.Filtration