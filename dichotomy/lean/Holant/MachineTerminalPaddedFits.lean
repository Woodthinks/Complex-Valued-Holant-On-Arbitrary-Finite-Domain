import Holant.MachineTerminalPaddedCanonical
import Holant.MachineTerminalNumberedFrame

/-! A geometric joint frame extends to the fixed padded slot alphabet
without changing its columns or introducing any numerical gauge. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Field K]
  {d : ℕ} {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (number : I ↪ Fin d) (bound : ∀ i,Fintype.card (A i) ≤ d)
  {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (Word A) K} {V : Matrix (Word A) D K}

local notation "s" => (paddedShape number (nativeSize bound))
local notation "e" => (paddedWordEquiv number bound)

omit [DecidableEq D] in
/-- Missing numbers carry a zero slot projector and a one-point word
coordinate. -/
theorem Fits.padded (h : Fits P Q canonicalSlot U V) :
    Fits P (numberedProjector number Q) (shapeSlot s)
      (U.submatrix id (e).symm) (V.submatrix (e).symm id) := by
  have project : U.submatrix id (e).symm * V.submatrix (e).symm id = P := by
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,h.project]
  have inverse : V.submatrix (e).symm id * U.submatrix id (e).symm = 1 := by
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,h.inverse,Matrix.submatrix_one_equiv]
  refine ⟨project,inverse,?_⟩
  intro j
  by_cases present : ∃ i,number i = j
  · obtain ⟨i,rfl⟩ := present
    rw [numberedProjector_at,shapeSlot]
    have positive : (s (number i)).val ≠ 0 := by
      rw [paddedShape_at]
      exact Fintype.card_pos.ne'
    rw [ite_eq_right positive,h.slots]
    let f := Equiv.prodCongr e e
    have forward : stack U V =
        (stack (U.submatrix id (e).symm) (V.submatrix (e).symm id)).submatrix id f := by
      ext ⟨a,b⟩ ⟨x,y⟩
      simp [stack,f]
    have backward : stack V U =
        (stack (V.submatrix (e).symm id) (U.submatrix id (e).symm)).submatrix f id := by
      ext ⟨a,b⟩ ⟨x,y⟩
      simp [stack,f]
    rw [forward,backward,← canonicalSlot_padded number bound (K:=K) i,
      Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  · have missing : ∀ i,number i ≠ j := by simpa using present
    rw [numberedProjector_absent number Q j missing,shapeSlot,
      show (s j).val = 0 from by rw [paddedShape_absent number (nativeSize bound) j missing],
      ite_eq_left rfl,Matrix.mul_zero,Matrix.zero_mul]

end Holant.Oracle.Chart.JointFrame
