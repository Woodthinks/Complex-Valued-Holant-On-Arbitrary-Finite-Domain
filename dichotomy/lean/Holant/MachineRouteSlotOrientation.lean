import Holant.MachineTerminalSelectedRouteSlot
import Holant.MachineTerminalPaired

/-! The two orientations of a physical wire use transpose-related
slot lifts and a single readable side bit. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Oracle Oracle.Chart Matrix
open scoped Classical

variable {X A K : Type} [Fintype X] [Fintype A] [Field K]
  {P : Matrix X X K} (s : SlotLift P A)

def transpose : SlotLift Pᵀ A where
  U := s.Vᵀ
  V := s.Uᵀ
  project := by rw [← Matrix.transpose_mul,s.project]
  inverse := by rw [← Matrix.transpose_mul,s.inverse,Matrix.transpose_one]

def oriented (side : Bool) : SlotLift (Oracle.Chart.oriented side P) A := by
  cases side
  · exact s
  · exact s.transpose

private theorem oriented_left (side : Bool) (a : X) (b : A × A) :
    (if side = true then s.V b a else s.U a b) = (s.oriented side).U a b := by
  cases side <;> rfl

private theorem oriented_right (side : Bool) (a : A × A) (b : X) :
    (if side = true then s.U b a else s.V a b) = (s.oriented side).V a b := by
  cases side <;> rfl

variable {Y : Type} {enc : Y → Word} {L : Y → Type} [∀ y,Field (L y)]
  {e : Index L} {P₀ : ∀ y,Matrix X X (L y)} (f : ∀ y,SlotLift (P₀ y) A)
  (side : Y → Bool)

theorem oriented_read (test : Tests enc side)
    (left : MatRead enc e (fun y => (f y).U)) (right : MatRead enc e (fun y => (f y).V)) :
    MatRead enc e (fun y => ((f y).oriented (side y)).U) ∧
      MatRead enc e (fun y => ((f y).oriented (side y)).V) := by
  constructor
  · intro a b
    exact (Index.Item.choose (test.map (· = true)) (right b a) (left a b)).cong
      (fun y => (f y).oriented_left (side y) a b)
  · intro a b
    exact (Index.Item.choose (test.map (· = true)) (left b a) (right a b)).cong
      (fun y => (f y).oriented_right (side y) a b)

end Holant.Oracle.Transfer.SlotLift
