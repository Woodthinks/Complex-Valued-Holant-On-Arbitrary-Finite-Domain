import Holant.MachineTerminalSlotWordEquiv
import Holant.MachineTerminalShapeSlotGauge

/-! Retype a padded joint slot to its physical letter, preserving the
same gauge that acts on the native coefficient tensor. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer
open scoped Classical

variable {I J D K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype D] [Field K] {d : ℕ} {A : I → Type}
  [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {s : Shape J d} (number : I ↪ J) (letter : ∀ i,A i ≃ ShapeLetter s (number i))
  (word : Word A ≃ ShapeWord s)
  (coordinates : ∀ z i,word z (number i) = letter i (z i))
  (padding : ∀ j,(∀ i,number i ≠ j) → Subsingleton (ShapeLetter s j))
  {P : Matrix D D K} {Q : J → Matrix (D × D) (D × D) K}
  (U V : Matrix D (Word A) K) (U' V' : Matrix D (Word A) K)

include coordinates padding in
/-- Both local route matrices use the coefficient gauge in the
physical letter numbering. The inverse frames are given in transposed
storage solely to keep the input word maps uniform. -/
theorem renamed_route_slot_gauge
    (physical : Fits P Q (shapeSlot s) (U.submatrix id word.symm) (Vᵀ.submatrix word.symm id))
    (searched : Fits P Q (shapeSlot s) (U'.submatrix id word.symm) (V'ᵀ.submatrix word.symm id))
    (unit : ∀ j,(Fintype.card (Rest (ShapeLetter s) j) : K) ≠ 0)
    (X Z : ∀ j,Matrix (ShapeLetter s j) (ShapeLetter s j) K)
    (xz : ∀ j,X j * Z j = 1) (zx : ∀ j,Z j * X j = 1)
    (slot : ∀ j (M : Matrix (ShapeLetter s j) (ShapeLetter s j) K),
      (V'ᵀ.submatrix word.symm id) *
        ((U.submatrix id word.symm) * slotMatrix j M * (Vᵀ.submatrix word.symm id)) *
          (U'.submatrix id word.symm) = slotMatrix j (X j * M * Z j))
    (i : I) (positive : 0 < (s (number i)).val) :
    let x := (X (number i)).submatrix (letter i) (letter i)
    let z := (Z (number i)).submatrix (letter i) (letter i)
    (stack U' V'ᵀ * slotEmbedding (A := A) (K := K) i =
      (stack U Vᵀ * slotEmbedding (A := A) (K := K) i) * stack z x) ∧
    (slotReadback (K := K) (A := A) i * stack V'ᵀ U' =
      stack x z * (slotReadback (K := K) (A := A) i * stack Vᵀ U)) := by
  let _ : ∀ j,Nonempty (ShapeLetter s j) := fun j =>
    ⟨word (fun a => Classical.choice (inferInstance : Nonempty (A a))) j⟩
  let f := (letter i).prodCongr (letter i)
  have base := slotWord_lift number letter word coordinates padding U Vᵀ i
  have found := slotWord_lift number letter word coordinates padding U' V'ᵀ i
  have change := physical.routeShapeSlot_change searched unit X Z xz zx slot (number i) positive
  have embed : (stack (Z (number i)) (X (number i))).submatrix f f =
      stack ((Z (number i)).submatrix (letter i) (letter i))
        ((X (number i)).submatrix (letter i) (letter i)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rfl
  have back : (stack (X (number i)) (Z (number i))).submatrix f f =
      stack ((X (number i)).submatrix (letter i) (letter i))
        ((Z (number i)).submatrix (letter i) (letter i)) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    rfl
  constructor
  · have h := congrArg (fun M => M.submatrix id f) change.1
    simp only [Fits.routeShapeSlot] at h
    rw [found.1,Matrix.submatrix_mul _ _ id f f f.bijective,base.1,embed] at h
    exact h
  · have h := congrArg (fun M => M.submatrix f id) change.2
    simp only [Fits.routeShapeSlot] at h
    rw [found.2,Matrix.submatrix_mul _ _ f f id f.bijective,base.2,back] at h
    exact h

end Holant.Oracle.Chart.JointFrame
