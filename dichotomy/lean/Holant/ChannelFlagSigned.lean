import Holant.ChannelFlagLinkWalk
import Holant.ChannelFlagQRStep

/-!
# Links on dual carriers

Incoming and outgoing positions may use either orientation. Reversing
the orientation changes signs and replaces each frame by its inverse
transpose. Vanishing centered weights propagate in both directions.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}


def turn (b : Bool) (u : X → ℝ) : X → ℝ := fun i => signed b (u i)

def face (b : Bool) (g : (Matrix X X K)ˣ) : (Matrix X X K)ˣ :=
  if b then Triangular.flip g⁻¹ else g

omit [Fintype X] [DecidableEq X] in
theorem turn_twice (b : Bool) (u : X → ℝ) : turn b (turn b u) = u := by
  cases b <;> simp [turn,signed,funext_iff]

omit [DecidableEq X] in
theorem turn_sum (b : Bool) (h : ∑ i, u i = 0) : ∑ i, turn b u i = 0 := by
  cases b <;> simp [turn,signed,h]

theorem face_entry (b : Bool) (g : (Matrix X X K)ˣ) (i j : X) :
    (face b g).val i j = Fiber.entry g b i j := by cases b <;> rfl

theorem face_back (b : Bool) (g : (Matrix X X K)ˣ) (i j : X) :
    (face b g).inv i j = Fiber.entry g (!b) j i := by cases b <;> rfl

theorem face_twice (b : Bool) (g : (Matrix X X K)ˣ) : face b (face b g) = g := by
  cases b <;> rfl

theorem face_mul (b : Bool) (g h : (Matrix X X K)ˣ) :
    face b (g*h) = face b g * face b h := by
  cases b
  · rfl
  exact Units.ext (transpose_mul _ _)

theorem face_iso (b : Bool) {g : (Matrix X X K)ˣ}
    (h : Triangular.Iso u u g) : Triangular.Iso (turn b u) (turn b u) (face b g) := by
  cases b
  · exact h
  exact ⟨fun i j e => neg_le_neg (h.2 j i e),fun i j e => neg_le_neg (h.1 j i e)⟩

def framed (g : (Matrix X X K)ˣ) (h : (Matrix Y Y K)ˣ) (A : Map K X Y) : Map K X Y where
  val := h.val * A.val * g.inv
  back := g.val * A.back * h.inv
  val_back := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc g.inv,
      ← Matrix.mul_assoc g.inv,g.inv_val,Matrix.one_mul,← Matrix.mul_assoc A.val,
      A.val_back,Matrix.one_mul,h.val_inv]
  back_val := by
    rw [Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc h.inv,
      ← Matrix.mul_assoc h.inv,h.inv_val,Matrix.one_mul,← Matrix.mul_assoc A.back,
      A.back_val,Matrix.one_mul,g.val_inv]

theorem propagated {A : Map K X Y} (h : Filtered u v A) :
    (∀ a, u a = 0) ↔ ∀ b, v b = 0 := by
  have to_right {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      {x : X → ℝ} {y : Y → ℝ} {B : Map K X Y}
      (e : Filtered x y B) (hx : ∀ a, x a = 0) (b : Y) : y b = 0 := by
    have hn : (B.val * B.back) b b ≠ 0 := by rw [B.val_back,one_apply_eq]; exact one_ne_zero
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hn
    exact ((e.1 b a (left_ne_zero_of_mul ha)).antisymm
      (e.2 a b (right_ne_zero_of_mul ha))).trans (hx a)
  exact ⟨to_right h,to_right (B := A.inv) ⟨h.2,h.1⟩⟩

omit [Fintype X] [DecidableEq X] in
theorem turned_zero (b : Bool) : (∀ i, turn b u i = 0) ↔ ∀ i, u i = 0 := by
  cases b <;> simp [turn,signed]


end Link
end Holant.Channel.Filtration