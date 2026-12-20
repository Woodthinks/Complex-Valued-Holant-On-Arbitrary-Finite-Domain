import Holant.ScalarCoverVertexTable
import Holant.ScalarCoverSlotOrdinal

/-! Reading the two representatives of a normalized line in any port
whose carrier ordinals agree with the head's carrier ordinals. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Descent Oracle.Chart.Weyl Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

theorem tableOp_data {L D E : Type} [Field L] {ν : Place L}
    [Fintype D] [DecidableEq D] [Fintype E]
    (H : LetterLift ν D) (b : Bool) (e : E ≃ D) (he : ∀ z,HEq (e z) z)
    {m : ℕ} (spin : E ≃ Fin m)
    (order : ∀ a,(spin a).val = (Fintype.equivFin E a).val)
    (undo : H.V * H.U = 1)
    (lookup : Bool → ℕ → ℕ → L)
    (read : ∀ back,lookup back = letterTable ((if back then H.V else H.U).map ν.reduce)) :
    let tab := fun x : Bool => Matrix.of fun a c : Fin m => lookup x a.val c.val
    tab false * tab true = 1 ∧
    (if b then (tab true)ᵀ else tab false) =
      ((H.localOp b e).map ν.reduce).submatrix spin.symm spin.symm := by
  let f := spin.symm.trans e
  let tab := fun x : Bool => Matrix.of fun a c : Fin m => lookup x a.val c.val
  have ord (a : Fin m) : a.val = (Fintype.equivFin D (f a)).val := by
    have h := order (spin.symm a)
    rw [spin.apply_symm_apply] at h
    exact h.trans (carrierOrdinal (he _)).symm
  have take (x : Bool) : tab x =
      ((if x then H.V else H.U).map ν.reduce).submatrix f f := by
    ext a c
    change lookup x a.val c.val = _
    rw [read,ord a,ord c]
    exact letterTable_read _ _ _
  change tab false * tab true = 1 ∧ (if b then (tab true)ᵀ else tab false) = _
  rw [take false,take true]
  constructor
  · change (H.U.map ν.reduce).submatrix f f * (H.V.map ν.reduce).submatrix f f = _
    have back : H.U * H.V = 1 := mul_eq_one_comm.mp undo
    rw [Matrix.submatrix_mul_equiv,← Matrix.map_mul,back]
    simp
  · cases b <;> rfl

end Holant.Oracle.Modular.TerminalProjectors
