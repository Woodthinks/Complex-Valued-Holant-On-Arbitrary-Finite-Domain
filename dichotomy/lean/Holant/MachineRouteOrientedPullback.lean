import Holant.MachineRoutePullbackExact

/-! The exact pullback survives either wire orientation and any
equivalence used to number the physical slot letters. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

variable {D A B K : Type} [Fintype D] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Field K]
  {P : Matrix D D K} (physical searched : SlotLift P A)
  (X Z : Matrix A A K) (xz : X * Z = 1) (zx : Z * X = 1)

include xz zx

theorem oriented_reindexed_gauge_inverse (side : Bool) (letter : B ≃ A) :
    let H := (if side then Zᵀ else X).submatrix letter letter
    let H' := (if side then Xᵀ else Z).submatrix letter letter
    H * H' = 1 ∧ H' * H = 1 := by
  cases side <;> simp only [Bool.false_eq_true,ite_false,ite_true]
  · constructor
    · rw [Matrix.submatrix_mul_equiv,xz,Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv,zx,Matrix.submatrix_one_equiv]
  · constructor
    · rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,xz,
        Matrix.transpose_one,Matrix.submatrix_one_equiv]
    · rw [Matrix.submatrix_mul_equiv,← Matrix.transpose_mul,zx,
        Matrix.transpose_one,Matrix.submatrix_one_equiv]

/-- The very same reindexed gauge that acts on the native ket pulls the
searched endpoint back to the physical mask endpoint. -/
theorem oriented_reindexed_gaugePullback (side : Bool) (letter : B ≃ A)
    (first : searched.U = physical.U * stack Z X)
    (second : searched.V = stack X Z * physical.V) :
    let H := (if side then Zᵀ else X).submatrix letter letter
    let H' := (if side then Xᵀ else Z).submatrix letter letter
    let inverse := oriented_reindexed_gauge_inverse X Z xz zx side letter
    (((searched.oriented side).retype letter).gaugePullback H H' (recode_inverse inverse.1) (recode_inverse inverse.2)) =
      ((physical.oriented side).retype letter) := by
  let H₀ := if side then Zᵀ else X
  let H₁ := if side then Xᵀ else Z
  have oriented := oriented_slot_gauge physical searched X Z first second side
  have retyped := retyped_slot_gauge (physical.oriented side) (searched.oriented side)
    H₀ H₁ oriented.1 oriented.2 letter
  have inverse := oriented_reindexed_gauge_inverse X Z xz zx side letter
  exact gaugePullback_eq_physical _ _ _ _ (recode_inverse inverse.1)
    (recode_inverse inverse.2) retyped.1 retyped.2

/-- The endpoint frames can initially carry separately defined
projectors; the reciprocal gauge identifies those projectors too. -/
theorem oriented_reindexed_pullback_matrices {Q : Matrix D D K}
    (physical : SlotLift P A) (searched : SlotLift Q A)
    (side : Bool) (letter : B ≃ A)
    (first : searched.U = physical.U * stack Z X)
    (second : searched.V = stack X Z * physical.V) :
    let H := (if side then Zᵀ else X).submatrix letter letter
    let H' := (if side then Xᵀ else Z).submatrix letter letter
    let inverse := oriented_reindexed_gauge_inverse X Z xz zx side letter
    let pull := ((searched.oriented side).retype letter).gaugePullback H H' (recode_inverse inverse.1) (recode_inverse inverse.2)
    pull.U = ((physical.oriented side).retype letter).U ∧
      pull.V = ((physical.oriented side).retype letter).V := by
  have same : Q = P := by
    calc
      Q = searched.U * searched.V := searched.project.symm
      _ = physical.U * physical.V := by
        rw [first,second]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (stack Z X) (stack X Z),stack_mul,zx,stack_one,Matrix.one_mul]
      _ = P := physical.project
  subst Q
  have eq := oriented_reindexed_gaugePullback physical searched X Z xz zx side letter first second
  exact ⟨congrArg SlotLift.U eq,congrArg SlotLift.V eq⟩

end Holant.Oracle.Transfer.SlotLift
