import Holant.MachineFibreSeedPaddedOutput

/-! The source and physical orientations agree under the actual endpoint name. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A B C I K : Type} [Field K]
  [Fintype D] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] {P Q : Matrix D D K}

theorem padded_source_iff (mask : SlotLift P A) (searched : SlotLift Q A)
    (X Z : Matrix A A K) (xz : X * Z = 1) (zx : Z * X = 1)
    (side actual : Bool) (hside : actual = side) (letter : A ≃ B)
    (first : searched.U = mask.U * stack Z X)
    (second : searched.V = stack X Z * mask.V)
    (U V : Matrix B B K)
    (hu : U = (if side then Zᵀ else X).submatrix letter.symm letter.symm)
    (hv : V = (if side then Xᵀ else Z).submatrix letter.symm letter.symm)
    (idx : I ≃ D) (castE : B ≃ C)
    (u : Matrix I (C × C) K) (v : Matrix (C × C) I K)
    (read : let e := letter.trans castE
            let f := e.prodCongr e
            u = (if actual then searched.Vᵀ else searched.U).submatrix idx f.symm ∧
            v = (if actual then searched.Uᵀ else searched.V).submatrix f.symm idx)
    (R : Matrix (A × A) (A × A) K) {J : Type} (φ : J → K) (M : Bool → Matrix D D J) :
    let e := letter.symm.prodCongr letter.symm
    let f := castE.symm.prodCongr castE.symm
    (mask.oriented side).U * R * (mask.oriented side).V = (M side).map φ ↔
      u * (stack U V * R.submatrix e e * stack V U).submatrix f f * v =
        ((M actual).submatrix idx idx).map φ := by
  subst actual
  exact padded_output_iff mask searched X Z xz zx side letter.symm first second U V hu hv idx
    castE.symm u v read.1 read.2 R ((M side).map φ)

end Holant.Oracle.Transfer.SlotLift
