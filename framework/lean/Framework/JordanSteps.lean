import Framework.OnePortMaps

/-! Coordinates in a union of Jordan chains. The width is the length minus one. Values assigned to up at the top and down at the bottom are immaterial. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix
structure Chains (D : Type) where
  a : D → ℕ
  w : D → ℕ
  up : D → D
  down : D → D
  bounded (x : D) : a x ≤ w x
  step (x : D) : a x < w x → a (up x)=a x+1 ∧ w (up x)=w x ∧ down (up x)=x
  before (x : D) : 0 < a x → a (down x)+1=a x ∧ w (down x)=w x ∧ up (down x)=x

variable {D : Type} (J : Chains D) [DecidableEq D]

def shift : Matrix D D ℂ :=
  Matrix.of fun x y => if J.a y < J.w y ∧ J.up y=x then 1 else 0

omit [DecidableEq D] in
theorem flip (x y : D) : J.a y < J.w y ∧ J.up y=x ↔ 0 < J.a x ∧ J.down x=y := by
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨k,_,t⟩ := J.step y h
    exact ⟨by omega,t⟩
  rintro ⟨h,rfl⟩
  obtain ⟨k,u,t⟩ := J.before x h
  have := J.bounded x
  exact ⟨by omega,t⟩

theorem column (x y : D) :
    shift J x y=if J.a y < J.w y then if x=J.up y then 1 else 0 else 0 := by
  simp [shift,eq_comm,ite_and]

theorem row (x y : D) :
    shift J x y=if 0 < J.a x then if J.down x=y then 1 else 0 else 0 := by
  simp only [shift,of_apply,flip,ite_and]

variable [Fintype D] (M : Matrix D D ℂ)

theorem shift_left (x y : D) :
    (shift J*M) x y=if 0 < J.a x then M (J.down x) y else 0 := by
  by_cases b : 0 < J.a x <;> simp [Matrix.mul_apply,row,b]

theorem shift_right (x y : D) :
    (M*(shift J)ᵀ) x y=if 0 < J.a y then M x (J.down y) else 0 := by
  by_cases b : 0 < J.a y <;> simp [Matrix.mul_apply,row,b]

theorem raise_left (x y : D) :
    ((shift J)ᵀ*M) x y=if J.a x < J.w x then M (J.up x) y else 0 := by
  by_cases b : J.a x < J.w x <;> simp [Matrix.mul_apply,column,b]

theorem raise_right (x y : D) :
    (M*shift J) x y=if J.a y < J.w y then M x (J.up y) else 0 := by
  by_cases b : J.a y < J.w y <;> simp [Matrix.mul_apply,column,b]

end Holant.Framework.Sliding
