import Holant.ScalarCoverNativeUnits

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed
open Matrix Channel Cook.Directed Change Slot.Array Many.Local
open Channel.Filtration.Physical (Input)
open Holant.Pauli.Torus PhaseFlow.Palette Oracle.Chart Oracle.Tour
open scoped Classical

/-- Nonzero reduced entries survive the two diagonal unit changes in each matrix. -/
theorem sectorDiagonal.preserves {P k : Type} [Field k] {ν : Descent.Place k}
    {A B : P → Type} {M : ∀ p, Matrix (A p) (B p) k}
    {N : ∀ p, Matrix (A p) (B p) ν.A}
    (diag : ∀ p, sectorDiagonalAt ν (M p) (N p)) (p : P) :
    ∀ i j, ν.reduce (N p i j) ≠ 0 → M p i j ≠ 0 :=
  sectorDiagonalAt.preserves (diag p)

end Holant.Pauli.Sites.Selection.Plan.Viewed
