import Holant.ResiduePhaseBookHit

set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "view" => n.placement.viewed

variable (v : Fin G.vertices) (row : (n.scan.Selection).LabelsAt v)
  (live : (n.scan.Selection).ketAt (n.scan.r.updated n.scan.adjusted book.original) v row ≠ 0)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

/-- Place the lift over an explicit row. This keeps all the alphabets
and the two selected row positions fixed as the occupancy proof varies. -/
abbrev aligned_retained_at
    {I₀ I₁ : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] [Fintype I₁] [DecidableEq I₁]
    (leftLetter : I₀ ≃ (W).Row v row i)
    (rightLetter : I₁ ≃ (W).Row v row j) (align : I₀ ≃ I₁)
    (slice : PairRest (D := (W).Row v row) i j)
    (P : Matrix I₀ I₁ k) (Q : Matrix I₀ I₀ k)
    (origin : P = (readPairColumn i j different (fun w =>
      Descent.reduce n.place n.actualPrimal v ((view).word v row w)) slice).submatrix
        leftLetter rightLetter)
    (inv : P.submatrix id align * Q = 1 ∧ Q * P.submatrix id align = 1)
    (scale : ℂ) :=
  book.aligned_retained_slice v ⟨row,live⟩ i j different leftLetter rightLetter
    align slice P Q origin inv (scale := scale)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
