import Holant.MachineFibreSeedSourceEquation

/-! Source readout at the chosen orientation, before selecting a local product gauge. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A B C I K : Type} [Field K]
  [Fintype D] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] {P Q : Matrix D D K}

abbrev padded_source_family (mask : SlotLift P A) (searched : SlotLift Q A)
    (side actual : Bool) (hside : actual = side) (letter : A ≃ B)
    (idx : I ≃ D) (castE : B ≃ C)
    (u : Matrix I (C × C) K) (v : Matrix (C × C) I K)
    (read : let e := letter.trans castE
            let f := e.prodCongr e
            u = (if actual then searched.Vᵀ else searched.U).submatrix idx f.symm ∧
            v = (if actual then searched.Uᵀ else searched.V).submatrix f.symm idx)
    {J L : Type} (φ : J → K) (M : L → Bool → Matrix D D J)
    (X Z : Matrix A A K) (xz : X * Z = 1) (zx : Z * X = 1)
    (first : searched.U = mask.U * stack Z X)
    (second : searched.V = stack X Z * mask.V)
    (U V : Matrix B B K)
    (hu : U = (if side then Zᵀ else X).submatrix letter.symm letter.symm)
    (hv : V = (if side then Xᵀ else Z).submatrix letter.symm letter.symm)
    (R : Matrix (A × A) (A × A) K) (m : L) :=
  padded_source_iff mask searched X Z xz zx side actual hside letter first second U V hu hv
    idx castE u v read R φ (M m)

end Holant.Oracle.Transfer.SlotLift
