import Holant.ChannelFlagTracePair
import Holant.ChannelFlagProjection

/-!
# Common supports at a physical minimum

At the first minimum, projecting the other end of an edge keeps us
inside both the physical cone and the orbit closure. Its norm cannot
decrease, so the projection fixes the whole operator.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {S : Set (Gate (root C) D)} {T U : Many.Op C D}

open Channel (powerAt powerAt_support powerAt_mul powerAt_pos)

variable [Nonempty D] {P : Gauge.M D}

theorem row_fixed (a : C) (hp : Pᴴ = P) (he : P * P = P)
    (h : P * row T a = row T a) : slot a P * T = T := by
  have hs : (slot a P)ᴴ = slot a P := by rw [slot_adj,hp]
  have hi : slot a P * slot a P = slot a P := by rw [← slot_mul,he]
  apply fixed_of_pair _ _ (projected_left hs hi)
  rw [row_pair,h]
  have hx := row_pair a T 1
  rw [slot_one,Matrix.one_mul,Matrix.one_mul] at hx
  exact hx.symm

theorem col_fixed (a : C) (hp : Pᴴ = P) (he : P * P = P)
    (h : P * col T a = col T a) : T * slot a P = T := by
  have hs : (slot a P)ᴴ = slot a P := by rw [slot_adj,hp]
  have hi : slot a P * slot a P = slot a P := by rw [← slot_mul,he]
  apply fixed_of_pair _ _ (projected_right hs hi)
  rw [col_pair,h]
  have hx := col_pair a T 1
  rw [slot_one,Matrix.mul_one,Matrix.one_mul] at hx
  exact hx.symm

theorem Minimum.left (H : Physical S) (m : Minimum S T U) (a : C)
    (hp : Pᴴ = P) (he : P * P = P) (hg : (spot D (a,false)).Allows S P)
    (h : U * slot a P = U) : slot a P * U = U := by
  have hs : (slot a P)ᴴ = slot a P := by rw [slot_adj,hp]
  have hi : slot a P * slot a P = slot a P := by rw [← slot_mul,he]
  exact fixed_of_norm _ _ (projected_left hs hi)
    (m.norm _ (m.limit_again (approach_left a he h)) ((slot_available H _ _ hg).mul m.mem))

theorem Minimum.right (H : Physical S) (m : Minimum S T U) (a : C)
    (hp : Pᴴ = P) (he : P * P = P) (hg : (spot D (a,false)).Allows S P)
    (h : slot a P * U = U) : U * slot a P = U := by
  have hs : (slot a P)ᴴ = slot a P := by rw [slot_adj,hp]
  have hi : slot a P * slot a P = slot a P := by rw [← slot_mul,he]
  exact fixed_of_norm _ _ (projected_right hs hi)
    (m.norm _ (m.limit_again (approach_right a he h)) (m.mem.mul (slot_available H _ _ hg)))

def Fits (U : Many.Op C D) (a : C) (P : Gauge.M D) : Prop :=
  slot a P * U = U ∧ U * slot a P = U

theorem Minimum.rows (H : Physical S) (m : Minimum S T U) (a : C) :
    Fits U a (powerAt (row_pos U a) 0) := by
  have hp := powerAt_support (row_pos U a)
  have he : powerAt (row_pos U a) 0 * powerAt (row_pos U a) 0 =
      powerAt (row_pos U a) 0 := by rw [powerAt_mul,zero_add]
  have hx := row_fixed a hp.hermitian he hp.fixed
  exact ⟨hx,m.right H a hp.hermitian he (H.supported_power _ (m.mem.row H a) 0) hx⟩

theorem Minimum.cols (H : Physical S) (m : Minimum S T U) (a : C) :
    Fits U a (powerAt (col_pos U a) 0) := by
  have hp := powerAt_support (col_pos U a)
  have he : powerAt (col_pos U a) 0 * powerAt (col_pos U a) 0 =
      powerAt (col_pos U a) 0 := by rw [powerAt_mul,zero_add]
  have hx := col_fixed a hp.hermitian he hp.fixed
  exact ⟨m.left H a hp.hermitian he (H.supported_power _ (m.mem.col H a) 0) hx,hx⟩

end Holant.Many.Restart