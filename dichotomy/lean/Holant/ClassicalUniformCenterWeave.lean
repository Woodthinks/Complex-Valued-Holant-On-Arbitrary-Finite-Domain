import Holant.ClassicalUniformCenter
import Holant.ClassicalHistoryGram

/-! The uniform center rearrangement is the controlled Gram network
in a fixed four-wire order. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical

variable {X : Type} [Fintype X] [DecidableEq X]

def centerWeave : Equiv.Perm (HH (X := X)) where
  toFun := fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ((a,c),(b,d))
  invFun := fun ⟨⟨a,b⟩,⟨c,d⟩⟩ => ((a,c),(b,d))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl

omit [Fintype X] [DecidableEq X] in
theorem centerWeave_involutive (x : HH (X := X)) : centerWeave (centerWeave x) = x := by
  rcases x with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

omit [Fintype X] [DecidableEq X] in
theorem centerWeave_symm : (centerWeave (X := X)).symm = centerWeave := by
  apply Equiv.ext
  rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

omit [Fintype X] [DecidableEq X] in
theorem rearrange_network (P : Op (HH (X := X))) :
    rearrange P = (network P).submatrix centerWeave centerWeave := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  rfl

omit [DecidableEq X] in
theorem rangeGram_network (P : Op (HH (X := X))) :
    rangeGram P = (network P * (network P)ᴴ).submatrix centerWeave centerWeave := by
  rw [rangeGram,rearrange_network,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]

end Holant.Pauli.UniformCenter
