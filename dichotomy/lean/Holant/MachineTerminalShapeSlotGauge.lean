import Holant.MachineTerminalJointGaugeAction
import Holant.MachineTerminalJointRouteSlot
import Holant.MachineTerminalJointRoutes

/-! The route lift at a real axis carries the same local gauge as the
joint coefficient tensor, even in the presence of padded axes. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {d : ℕ} {s : Shape I d} {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U U' : Matrix D (ShapeWord s) K} {V V' : Matrix (ShapeWord s) D K}

theorem recode_inverse {E : Type} [Fintype E] {l r : DecidableEq E}
    {X Y : Matrix E E K}
    (h : X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E K l _ _))) :
    X * Y = @OfNat.ofNat _ 1 (@One.toOfNat1 _ (@Matrix.one E K r _ _)) := by
  cases Subsingleton.elim l r
  exact h

theorem Fits.routeShapeSlot_change (h : Fits P Q (shapeSlot s) U V)
    (g : Fits P Q (shapeSlot s) U' V')
    (unit : ∀ i,(Fintype.card (Rest (ShapeLetter s) i) : K) ≠ 0)
    (X Z : ∀ i,Matrix (ShapeLetter s i) (ShapeLetter s i) K)
    (xz : ∀ i,X i * Z i = 1) (zx : ∀ i,Z i * X i = 1)
    (slot : ∀ i (M : Matrix (ShapeLetter s i) (ShapeLetter s i) K),
      V' * (U * slotMatrix i M * V) * U' = slotMatrix i (X i * M * Z i))
    (i : I) (positive : 0 < (s i).val) :
    let a := h.routeShapeSlot i positive (unit i)
    let b := g.routeShapeSlot i positive (unit i)
    b.U = a.U * stack (Z i) (X i) ∧ b.V = stack (X i) (Z i) * a.V := by
  let a := h.routeShapeSlot i positive (unit i)
  let b := g.routeShapeSlot i positive (unit i)
  have overlap := h.routing.routeSlot_overlap g.routing unit X Z
    (fun j => recode_inverse (xz j)) (fun j => recode_inverse (zx j)) slot i
  have forward : b.V * a.U = stack (X i) (Z i) := by
    exact overlap.1
  have backward : a.V * b.U = stack (Z i) (X i) := by
    exact overlap.2
  have inv : b.V * b.U = 1 := by
    refine b.inverse.trans ?_
    ext u v
    by_cases eq : u = v <;> simp [Matrix.one_apply,eq]
  have same : a.U * a.V = b.U * b.V := by rw [a.project,b.project]
  constructor
  · calc
      b.U = (b.U * b.V) * b.U := by rw [Matrix.mul_assoc,inv,Matrix.mul_one]
      _ = (a.U * a.V) * b.U := by rw [same]
      _ = a.U * (a.V * b.U) := by rw [Matrix.mul_assoc]
      _ = a.U * stack (Z i) (X i) := by rw [backward]
  · calc
      b.V = b.V * (b.U * b.V) := by rw [← Matrix.mul_assoc,inv,Matrix.one_mul]
      _ = b.V * (a.U * a.V) := by rw [same]
      _ = (b.V * a.U) * a.V := by rw [Matrix.mul_assoc]
      _ = stack (X i) (Z i) * a.V := by rw [forward]

end Holant.Oracle.Chart.JointFrame
