import Holant.ScalarCoverSlotOrdinal

/-! The two noncomputable enumeration maps agree after the
cardinality transport. This follows from uniqueness of truncation. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

theorem canonicalOrdinal {Y : Type} [Fintype Y] {m : ℕ}
    (e : Fintype.card Y = m) (y : Y) :
    (Fintype.equivFinOfCardEq e y).val = (Fintype.equivFin Y y).val := by
  subst m
  let _ := Classical.decEq Y
  have eq : Fintype.truncEquivFinOfCardEq (rfl : Fintype.card Y = Fintype.card Y) =
      Fintype.truncEquivFin Y := Subsingleton.elim _ _
  exact congrArg (fun x => (x.out y).val) eq

end Holant.Pauli.Sites.Selection.Plan.Viewed
