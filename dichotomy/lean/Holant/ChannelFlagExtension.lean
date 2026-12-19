import Holant.ChannelFlagDiamond

/-!
# Extension and automorphism of the coefficient field

Applying a field map entrywise respects edge actions, signed support,
initial forms and all chains of limits.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Packed

open Module Finset
open scoped Classical

variable {K C D : Type} [Field K] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]


open Physical (Group)

variable {L : Type} [Field L] (φ : K →+* L)

def lift (f : Tensor K C D) : Tensor L C D := fun x => φ (f x)

def extend (g : Group K C D) : Group L C D :=
  fun c => Units.map φ.mapMatrix.toMonoidHom (g c)

omit [Fintype C] [DecidableEq C] in
theorem entry_extend (g : Group K C D) (c : C) (a : Bool) (i j : D) :
    Fiber.entry (extend φ g c) a i j = φ (Fiber.entry (g c) a i j) := by cases a <;> rfl

omit [DecidableEq C] in
theorem kernel_extend (g : Group K C D) (x y : Word C D) :
    kernel (extend φ g) x y = φ (kernel g x y) := by
  simp only [kernel,map_prod,entry_extend]

theorem act_lift (g : Group K C D) (f : Tensor K C D) :
    act (extend φ g) (lift φ f) = lift φ (act g f) := by
  funext x
  simp only [lift,act,kernel_extend,map_sum,map_mul]

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem grade_lift (w : C → D → ℝ) (f : Tensor K C D) :
    grade (lift φ f) w = lift φ (grade f w) := by
  funext x
  by_cases h : weight w x = 0 <;> simp [lift,grade,h]

omit [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem safe_lift (f : Tensor K C D) (w : C → D → ℝ) : Safe (lift φ f) w ↔ Safe f w := by
  simp [Safe,lift]

variable {f h : Tensor K C D}

theorem Orbit.lift (e : Orbit f h) : Orbit (lift φ f) (lift φ h) := by
  obtain ⟨g,rfl⟩ := e
  exact ⟨extend φ g,act_lift _ _ _⟩

theorem Step.lift (e : Step f h) : Step (lift φ f) (lift φ h) := by
  obtain ⟨g,w,hg,rfl⟩ := e
  exact ⟨extend φ g,w,by rw [act_lift,safe_lift]; exact hg,by rw [act_lift,grade_lift]⟩

theorem below_lift (e : Below f h) : Below (lift φ f) (lift φ h) := by
  induction e with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (e.lift φ)


end Packed

end Holant.Channel.Filtration