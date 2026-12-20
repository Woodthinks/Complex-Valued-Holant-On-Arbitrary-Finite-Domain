import Holant.ScalarCoverNativePreservation
import Holant.ScalarTypedCycleDet

/-! A determinant-one pair remains nonzero under diagonal units on both ends. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Oracle.Tour

theorem sectorDiagonalAt.det_nonzero {ι κ k : Type} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Field k] {ν : Descent.Place k} {M : Matrix ι κ k} {N : Matrix ι κ ν.A}
    (h : sectorDiagonalAt ν M N) {d : Fintype.card ι = Fintype.card κ}
    (det : enumeratedDet (N.map ν.reduce) d = 1) : M ≠ 0 := by
  intro gone
  have killed : N.map ν.reduce = 0 := by
    ext i j
    by_contra ne
    exact h.preserves i j ne (congrArg (fun m : Matrix ι κ k => m i j) gone)
  let _ : Nonempty (Fin (Fintype.card ι)) := ⟨⟨0,Fintype.card_pos⟩⟩
  rw [killed] at det
  change (0 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) k).det = 1 at det
  rw [Matrix.det_zero] at det
  exact zero_ne_one det

end Holant.Pauli.Sites.Selection.Plan.Viewed
