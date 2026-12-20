import Holant.MachineTerminalSlotWordEquiv
import Holant.MachineWeylRename

/-! The same word equivalence transports an inserted line in the
physical chart and a measured line in the searched chart. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {K : Type} [Field K]

theorem insert_reframe {D X Y : Type} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (L : Matrix D Y K) (Q : Matrix X X K) (R : Matrix Y D K) :
    L * Q.submatrix f.symm f.symm * R = L.submatrix id f * Q * R.submatrix f id := by
  have back : (Q.submatrix f.symm f.symm).submatrix f f = Q := by
    ext a b
    simp
  calc
    _ = (L * Q.submatrix f.symm f.symm * R).submatrix (Equiv.refl D) (Equiv.refl D) := rfl
    _ = _ := by
      rw [← Matrix.submatrix_mul_equiv _ _ (Equiv.refl D) f (Equiv.refl D),
        ← Matrix.submatrix_mul_equiv _ _ (Equiv.refl D) f f,back]
      rfl

theorem pull_reframe {D X Y : Type} [Fintype D]
    (f : X ≃ Y) (L : Matrix Y D K) (Q : Matrix D D K) (R : Matrix D Y K) :
    (L * Q * R).submatrix f f = L.submatrix f id * Q * R.submatrix id f := by
  rw [← Matrix.submatrix_mul_equiv _ _ f (Equiv.refl D) f,
    ← Matrix.submatrix_mul_equiv _ _ f (Equiv.refl D) (Equiv.refl D)]
  rfl

variable {I J D : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : I → Type} {B : J → Type}
  [∀ i,Fintype (A i)] [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
  (number : I ↪ J) (letter : ∀ i,A i ≃ B (number i))
  (word : Word A ≃ Word B)
  (coordinates : ∀ x i,word x (number i) = letter i (x i))
  (padding : ∀ j,(∀ i,number i ≠ j) → Subsingleton (B j))
  (U : Matrix D (Word B) K) (V : Matrix (Word B) D K) (i : I)

local notation "u₀" => (U.submatrix id word)
local notation "v₀" => (V.submatrix word id)
local notation "letterPair" => ((letter i).prodCongr (letter i))
local notation "left₀" => (stack (u₀) (v₀) * slotEmbedding (A:=A) (K:=K) i)
local notation "right₀" => (slotReadback (A:=A) (K:=K) i * stack (v₀) (u₀))
local notation "left₁" => (stack U V * slotEmbedding (A:=B) (K:=K) (number i))
local notation "right₁" => (slotReadback (A:=B) (K:=K) (number i) * stack V U)

include coordinates padding

theorem slotWord_at_head :
    (left₁).submatrix id (letterPair) = (left₀) ∧
      (right₁).submatrix (letterPair) id = (right₀) := by
  have f : (u₀).submatrix id word.symm = U := by
    ext a b
    simp
  have g : (v₀).submatrix word.symm id = V := by
    ext a b
    simp
  have h := slotWord_lift number letter word coordinates padding (u₀) (v₀) i
  dsimp only at h
  rw [f,g] at h
  exact h

theorem insert_head_label (Q : Relay.Label (A i) K) :
    (left₁) * Q.submatrix (letterPair).symm (letterPair).symm * (right₁) =
      (left₀) * Q * (right₀) := by
  have h := slotWord_at_head number letter word coordinates padding U V i
  rw [insert_reframe,h.1,h.2]

theorem pull_head_label [Fintype D] (Q : Relay.Label D K) :
    ((right₁) * Q * (left₁)).submatrix (letterPair) (letterPair) =
      (right₀) * Q * (left₀) := by
  have h := slotWord_at_head number letter word coordinates padding U V i
  rw [pull_reframe,h.1,h.2]

end Holant.Oracle.Chart.JointFrame
