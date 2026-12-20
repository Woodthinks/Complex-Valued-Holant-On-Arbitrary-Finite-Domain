import Holant.MachineRegisteredMaskEquations

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A C X Y J K : Type} [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype C] [Fintype X] [Fintype Y]
  [Field J] [Field K] {P Q : Matrix X X K} {R : Matrix Y Y J}



omit [DecidableEq D] in
theorem NamedAt.of_read (searched : SlotLift Q D) (side : Bool) (letter : D ≃ C)
    (idx : Y ≃ X) (φ : J →+* K) (S : SlotLift R C)
    {e : D ≃ C} (same : letter = e)
    (read : S.U.map φ = (if side then searched.Vᵀ else searched.U).submatrix idx
               (e.prodCongr e).symm ∧
            S.V.map φ = (if side then searched.Uᵀ else searched.V).submatrix
               (e.prodCongr e).symm idx) :
    NamedAt searched side letter idx φ S := by
  subst letter
  exact read

end Holant.Oracle.Transfer.SlotLift
