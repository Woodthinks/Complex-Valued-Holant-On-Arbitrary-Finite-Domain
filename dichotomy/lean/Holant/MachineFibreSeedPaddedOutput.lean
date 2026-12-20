import Holant.MachineFibreSeedOriented

/-! Conversion of a physical mask to the numerical source lift,
including the port permutation, the padded letters and the end orientation. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A B C I K : Type} [Field K]
  [Fintype D] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] {P Q : Matrix D D K}

theorem padded_output_iff (mask : SlotLift P A) (searched : SlotLift Q A)
    (X Z : Matrix A A K) (xz : X * Z = 1) (zx : Z * X = 1)
    (side : Bool) (letter : B ≃ A)
    (first : searched.U = mask.U * stack Z X)
    (second : searched.V = stack X Z * mask.V)
    (U V : Matrix B B K)
    (hu : U = (if side then Zᵀ else X).submatrix letter letter)
    (hv : V = (if side then Xᵀ else Z).submatrix letter letter)
    (idx : I ≃ D) (castE : C ≃ B)
    (u : Matrix I (C × C) K) (v : Matrix (C × C) I K)
    (su : u = (if side then searched.Vᵀ else searched.U).submatrix idx ((castE.trans letter).prodCongr (castE.trans letter)))
    (sv : v = (if side then searched.Uᵀ else searched.V).submatrix ((castE.trans letter).prodCongr (castE.trans letter)) idx)
    (R : Matrix (A × A) (A × A) K) (M : Matrix D D K) :
    let e := letter.prodCongr letter
    let f := castE.prodCongr castE
    (mask.oriented side).U * R * (mask.oriented side).V = M ↔
      u * (stack U V * R.submatrix e e * stack V U).submatrix f f * v = M.submatrix idx idx := by
  have firstSide : (if side then searched.Vᵀ else searched.U) = (searched.oriented side).U := by
    cases side <;> rfl
  have lastSide : (if side then searched.Uᵀ else searched.V) = (searched.oriented side).V := by
    cases side <;> rfl
  rw [firstSide] at su
  rw [lastSide] at sv
  subst u
  subst v
  let e := letter.prodCongr letter
  let f := castE.prodCongr castE
  rw [oriented_line mask searched X Z xz zx side letter first second U V hu hv R]
  exact numbered_line idx f ((searched.oriented side).U.submatrix id e)
    ((searched.oriented side).V.submatrix e id) (stack U V * R.submatrix e e * stack V U) M

end Holant.Oracle.Transfer.SlotLift
