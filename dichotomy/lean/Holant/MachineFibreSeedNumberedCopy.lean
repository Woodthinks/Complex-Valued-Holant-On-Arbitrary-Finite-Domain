import Holant.MachineFibreLineAction

/-! A matrix descending in numbered coordinates gives an actual numerical
label after undoing the numbering and the side of its wire. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix Chart
open scoped Classical

variable {A B D L J Ω : Type} [Fintype B] [Field J] [Field Ω]

omit [Fintype B] [Field J] in
private theorem lineSide_self (b : Bool) (M : Relay.Label D J) :
    lineSide b (lineSide b M) = M := by cases b <;> rfl

theorem numbered_copy (θ : J →+* Ω) (U : Matrix L (B × B) J)
    (V : Matrix (B × B) L J) (idx : L ≃ D × D) (side : Bool) (e : B ≃ A)
    (P : Relay.Label A Ω) (Q : Relay.Label A J) (same : Q.map θ = P) :
    let f := e.prodCongr e
    ∃ M : Relay.Label D J,U.map θ * P.submatrix f f * V.map θ =
      ((lineSide side M).submatrix idx idx).map θ := by
  subst P
  let f := e.prodCongr e
  let W := U * Q.submatrix f f * V
  refine ⟨lineSide side (W.submatrix idx.symm idx.symm),?_⟩
  rw [lineSide_self,Matrix.submatrix_submatrix,Equiv.symm_comp_self,Matrix.submatrix_id_id]
  unfold W
  rw [Matrix.map_mul,Matrix.map_mul]
  rfl

end Holant.Oracle.Transfer
