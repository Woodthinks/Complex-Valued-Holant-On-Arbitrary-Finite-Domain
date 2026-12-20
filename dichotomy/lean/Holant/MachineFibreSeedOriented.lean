import Holant.MachineRouteOrientedPullback

/-! Conjugating a line on the slot and changing its two external indices. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A B C K : Type} [Field K]

theorem numbered_line [Fintype A] [Fintype B] (idx : C ≃ D) (e : B ≃ A)
    (U : Matrix D A K) (V : Matrix A D K)
    (R : Matrix A A K) (M : Matrix D D K) :
    U * R * V = M ↔ U.submatrix idx e * R.submatrix e e * V.submatrix e idx =
      M.submatrix idx idx := by
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  constructor
  · rintro rfl
    rfl
  · intro h
    have back := congrArg (fun N : Matrix C C K => N.submatrix idx.symm idx.symm) h
    simpa only [Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id] using back

variable [Fintype D] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {P Q : Matrix D D K}

theorem oriented_line (mask : SlotLift P A) (searched : SlotLift Q A)
    (X Z : Matrix A A K) (xz : X * Z = 1) (zx : Z * X = 1)
    (side : Bool) (letter : B ≃ A)
    (first : searched.U = mask.U * stack Z X)
    (second : searched.V = stack X Z * mask.V)
    (U V : Matrix B B K)
    (hu : U = (if side then Zᵀ else X).submatrix letter letter)
    (hv : V = (if side then Xᵀ else Z).submatrix letter letter)
    (R : Matrix (A × A) (A × A) K) :
    let e := letter.prodCongr letter
    (mask.oriented side).U * R * (mask.oriented side).V =
      (searched.oriented side).U.submatrix id e *
        (stack U V * R.submatrix e e * stack V U) *
      (searched.oriented side).V.submatrix e id := by
  subst U
  subst V
  let e := letter.prodCongr letter
  have pull := oriented_reindexed_pullback_matrices X Z xz zx mask searched side letter first second
  have pass := (numbered_line (Equiv.refl D) e (mask.oriented side).U
    (mask.oriented side).V R _).mp rfl
  change (mask.oriented side).U.submatrix id e * R.submatrix e e *
    (mask.oriented side).V.submatrix e id = (mask.oriented side).U * R * (mask.oriented side).V at pass
  rw [← pass]
  change ((mask.oriented side).retype letter).U * _ * ((mask.oriented side).retype letter).V = _
  rw [← pull.1,← pull.2]
  simp only [gaugePullback,retype,Matrix.mul_assoc,e]

end Holant.Oracle.Transfer.SlotLift
