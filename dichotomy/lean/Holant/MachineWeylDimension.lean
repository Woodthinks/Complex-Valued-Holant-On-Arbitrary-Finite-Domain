import Holant.MachineWeylBasis
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Matching the two group orders

The translations already have the dimension of the physical slot.
Fourier inversion shows that the character group has at least that
order. Searching only orders up to the slot dimension therefore
forces equality, and no two character labels describe the same row.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Chart.Weyl
open Matrix Quadratic
variable {G B D I k : Type} [Field k] [Fintype G] [Fintype B] [Fintype D]

theorem bound [DecidableEq D] {U : Matrix D G k} {V : Matrix G D k} (h : U * V = 1) :
    Fintype.card D ≤ Fintype.card G := by
  have s := (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
  rwa [h,Matrix.rank_one] at s

variable [AddCommGroup G] [AddCommGroup B]

def direct (P : Characters G B k) := Matrix.of fun x b => P.val b x
def back (P : Characters G B k) :=
  Matrix.of fun b x => P.val b (-x) * (Fintype.card B : k)⁻¹

omit [Fintype G] in
theorem unity [DecidableEq G] (P : Characters G B k) (h : (Fintype.card B : k) ≠ 0) :
    direct P * back P = 1 := by
  ext x y
  simp only [direct,back,Matrix.of_apply,Matrix.mul_apply,← mul_assoc,← Characters.add,
    ← Finset.sum_mul,Matrix.one_apply]
  split
  next e =>
    rw [e,add_neg_cancel]
    simp [h]
  next e =>
    rw [P.orthogonal (by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr e),zero_mul]

theorem lower (P : Characters G B k) (h : (Fintype.card B : k) ≠ 0) :
    Fintype.card G ≤ Fintype.card B := by
  classical
  exact bound (unity P h)

theorem faithful (P : Characters G B k) (h : (Fintype.card B : k) ≠ 0)
    (eq : Fintype.card G = Fintype.card B)
    {b c : B} (he : ∀ x, P.val b x = P.val c x) : b = c := by
  classical
  have i : back P * direct P = 1 :=
    (Matrix.mul_eq_one_comm_of_card_eq G B k eq).mp (unity P h)
  have y : (back P * direct P) b b = (back P * direct P) b c := by
    simp only [Matrix.mul_apply,direct,Matrix.of_apply,he]
  rw [i,Matrix.one_apply_eq,Matrix.one_apply] at y
  by_contra hn
  rw [ite_eq_right hn] at y
  exact one_ne_zero y

variable [DecidableEq G] [DecidableEq D]
  {Q : I → Matrix (D × D) (D × D) k} {U : Matrix D G k} {V : Matrix G D k}
  {P : Characters G B k}

omit [Fintype B] in
theorem Coordinates.card (h : Coordinates Q U V P) :
    Fintype.card G = Fintype.card D :=
  Nat.le_antisymm (bound h.inverse) (bound h.forward)

theorem Coordinates.both (h : Coordinates Q U V P)
    (hb : (Fintype.card B : k) ≠ 0) (upper : Fintype.card B ≤ Fintype.card D) :
    Fintype.card G = Fintype.card B :=
  Nat.le_antisymm (lower P hb) (upper.trans_eq h.card.symm)

end Holant.Oracle.Chart.Weyl
