import Holant.ClassicalSlot

/-!
# Extracting a factor inside one slot

An embedded full matrix algebra comes with matrix units on the
old slot. A choice of one orthonormal frame transported by these
units gives a rectangular grid of orthonormal vectors. The grid
implements the two new slots inside the old slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

open Center Conditional MatchedSpace

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]
  {F : C → C → Op A}

structure UnitsOn (F : C → C → Op A) : Prop where
  sum : ∑ i, F i i = 1
  mult : ∀ i j k l, F i j * F k l = if j = k then F i l else 0
  adj : ∀ i j, (F i j)ᴴ = F j i
  live : ∀ i, F i i ≠ 0

namespace UnitsOn

variable (h : UnitsOn F)

include h

theorem primitive (i : C) :
    ∃ (n : ℕ) (W : Matrix A (Fin n) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = F i i ∧ 0 < n := by
  have hs := (h.mult i i i i).trans (ite_eq_left rfl)
  have hp := Matrix.posSemidef_conjTranspose_mul_self (F i i)
  rw [h.adj,hs] at hp
  exact projection_frame hp hs (h.live i)

omit h [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq C] [DecidableEq D] in
def grid (F : C → C → Op A) (i : C) (W : Matrix A D ℂ) : Matrix A (C × D) ℂ :=
  Matrix.of fun a p => (F p.1 i * W) a p.2

theorem iso (i : C) (W : Matrix A D ℂ) (hw : Wᴴ * W = 1) (hp : W * Wᴴ = F i i) :
    (grid F i W)ᴴ * grid F i W = 1 := by
  ext ⟨k,x⟩ ⟨l,y⟩
  change ((F k i * W)ᴴ * (F l i * W)) x y = _
  rw [Matrix.conjTranspose_mul,h.adj,Matrix.mul_assoc,← Matrix.mul_assoc (F i k),h.mult]
  by_cases he : k = l
  · subst l
    rw [ite_eq_left rfl,← hp,Matrix.mul_assoc W,hw,Matrix.mul_one,hw]
    simp [Matrix.one_apply]
  rw [ite_eq_right he,Matrix.zero_mul,Matrix.mul_zero]
  simp [he]

theorem unit (i : C) (W : Matrix A D ℂ) (hp : W * Wᴴ = F i i) (k l : C) :
    action (grid F i W) (Matrix.single k l 1) = F k l := by
  have he : action (grid F i W) (Matrix.single k l 1) = (F k i * W) * (F l i * W)ᴴ := by
    ext a b
    simp [action_apply,expand,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.single_apply,
      Matrix.one_apply,grid,ite_and,mul_comm]
  rw [he,Matrix.conjTranspose_mul,h.adj,Matrix.mul_assoc,← Matrix.mul_assoc W,hp,h.mult,
    ite_eq_left rfl,h.mult,ite_eq_left rfl]

theorem onto (i : C) (W : Matrix A D ℂ) (hp : W * Wᴴ = F i i) :
    grid F i W * (grid F i W)ᴴ = 1 := by
  rw [← action_one,← Matrix.sum_single_one,map_sum]
  simp only [h.unit i W hp,h.sum]

end UnitsOn

end Slot

end Holant.Pauli

