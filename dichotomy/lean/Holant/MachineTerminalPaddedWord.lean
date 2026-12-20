import Holant.MachineTerminalShapePadding

/-! Reindex actual geometric words as padded searched words, keeping
every genuine slot coordinate and filling absent slots uniquely. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open scoped Classical

variable {I : Type} [Fintype I] {d : ℕ} {A : I → Type}
  [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (number : I ↪ Fin d) (bound : ∀ i,Fintype.card (A i) ≤ d)

def nativeSize (i : I) : Fin (d + 1) := ⟨Fintype.card (A i),Nat.lt_succ_of_le (bound i)⟩

def paddedLetter (i : I) : A i ≃ ShapeLetter (paddedShape number (nativeSize bound)) (number i) := by
  apply (Fintype.equivFin (A i)).trans
  apply finCongr
  rw [paddedShape_at]
  exact (max_eq_right (show 1 ≤ Fintype.card (A i) from Fintype.card_pos)).symm

def nativeToPadded (x : Word A) : ShapeWord (paddedShape number (nativeSize bound)) := fun j =>
  if h : ∃ i,number i = j then
    (h.choose_spec ▸ paddedLetter number bound h.choose (x h.choose))
  else ⟨0,lt_of_lt_of_le (by decide : 0 < 1) (le_max_left 1 _)⟩

def paddedToNative (x : ShapeWord (paddedShape number (nativeSize bound))) : Word A :=
  fun i => (paddedLetter number bound i).symm (x (number i))

theorem nativeToPadded_at (x : Word A) (i : I) :
    nativeToPadded number bound x (number i) = paddedLetter number bound i (x i) := by
  have h : ∃ k,number k = number i := ⟨i,rfl⟩
  rw [nativeToPadded,dite_eq_left h]
  have transport (k : I) (eq : number k = number i) :
      (eq ▸ paddedLetter number bound k (x k)) = paddedLetter number bound i (x i) := by
    have same := number.injective eq
    subst k
    rfl
  exact transport h.choose h.choose_spec

theorem nativeToPadded_absent (x : Word A) (j : Fin d) (missing : ∀ i,number i ≠ j) :
    (nativeToPadded number bound x j).val = 0 := by
  simp [nativeToPadded,missing]

def paddedWordEquiv : Word A ≃ ShapeWord (paddedShape number (nativeSize bound)) where
  toFun := nativeToPadded number bound
  invFun := paddedToNative number bound
  left_inv x := by
    funext i
    simp [paddedToNative,nativeToPadded_at]
  right_inv y := by
    funext j
    by_cases found : ∃ i,number i = j
    · obtain ⟨i,rfl⟩ := found
      simp [paddedToNative,nativeToPadded_at]
    · have missing : ∀ i,number i ≠ j := by simpa using found
      have zero : (paddedShape number (nativeSize bound) j).val = 0 := by
        rw [paddedShape_absent number (nativeSize bound) j missing]
      have size : max 1 ((paddedShape number (nativeSize bound) j).val) = 1 := by simp [zero]
      apply Fin.ext
      have yzero : (y j).val = 0 := Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ ((y j).isLt.trans_le size.le))
      rw [nativeToPadded_absent number bound _ j missing,yzero]

end Holant.Oracle.Chart.JointFrame
