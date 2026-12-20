import Holant.MachineRouteOrientedPullback
import Holant.MachineRouteJointSlotVisits
import Holant.MachineRouteBridgeGauge
import Holant.ResiduePhaseSlotEq

/-! Transport a physical gauge to the selected letter. The source uses
the indicated orientation. At the target the reversal and transpose
exchange the two inverse gauges. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Weyl Oracle.Chart.JointFrame
open scoped Classical

theorem gauge_at_letter {I D K : Type} (E : I → Type) (U : ∀ j,Matrix (E j) (E j) K)
    {i j : I} (same : i = j) (e : D ≃ E i) (f : D ≃ E j)
    (letter : f = e.trans (Equiv.cast (congrArg E same)))
    {M : Matrix D D K} (read : U i = M.submatrix e.symm e.symm) :
    U j = M.submatrix f.symm f.symm := by
  subst j
  subst f
  exact read

theorem transpose_at_opposite {A C D K : Type} (side : Bool) (align : A ≃ C) (e : C ≃ D)
    (X Z : Matrix D D K) {H : Matrix C C K}
    (read : H = (if !side then Xᵀ else Z).submatrix e e) :
    (Hᵀ).submatrix align align =
      (if side then Zᵀ else X).submatrix (align.trans e) (align.trans e) := by
  rw [read]
  cases side <;> rfl

variable {D A C X Y J K : Type} [Fintype D] [DecidableEq D]
  [Fintype A] [DecidableEq A] [Fintype C] [Fintype X] [Fintype Y]
  [Field J] [Field K] {P Q : Matrix X X K} {R : Matrix Y Y J}

/-- Pulling the selected endpoint back commutes with renaming its matrix
alphabet, extending its field, and numbering the slot in either direction. -/
theorem numbered_pullback
    (F G : Matrix D D K) (fg : F * G = 1) (gf : G * F = 1)
    (physical : SlotLift P D) (searched : SlotLift Q D)
    (side : Bool) (letter : D ≃ C) (align : A ≃ C)
    (first : searched.U = physical.U * stack G F)
    (second : searched.V = stack F G * physical.V)
    (idx : Y ≃ X) (φ : J →+* K) (S : SlotLift R C)
    (named : S.U.map φ = (if side then searched.Vᵀ else searched.U).submatrix idx
                  (letter.prodCongr letter).symm ∧
             S.V.map φ = (if side then searched.Uᵀ else searched.V).submatrix
                  (letter.prodCongr letter).symm idx)
    (H L : Matrix A A K) (right : H * L = 1) (left : L * H = 1)
    (hH : H = (if side then Gᵀ else F).submatrix (align.trans letter.symm) (align.trans letter.symm))
    (hL : L = (if side then Fᵀ else G).submatrix (align.trans letter.symm) (align.trans letter.symm)) :
    let pull := ((S.retype align).mapField φ).pullBy H L right left
    let mask := ((physical.oriented side).retype (align.trans letter.symm)).reindex idx
    pull.U = mask.U ∧ pull.V = mask.V := by
  have h := oriented_reindexed_pullback_matrices F G fg gf physical searched side
    (align.trans letter.symm) first second
  have hu := congrArg (fun M => M.submatrix idx id) h.1
  have hv := congrArg (fun M => M.submatrix id idx) h.2
  constructor
  · change ((S.U.map φ).submatrix id (align.prodCongr align)) * stack H L = _
    rw [named.1,hH,hL]
    cases side <;> exact hu
  · change stack L H * ((S.V.map φ).submatrix (align.prodCongr align) id) = _
    rw [named.2,hH,hL]
    cases side <;> exact hv

end Holant.Oracle.Transfer.SlotLift
