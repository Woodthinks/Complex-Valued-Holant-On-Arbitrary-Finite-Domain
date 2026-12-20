import Holant.ResiduePhaseAngularPair
import Holant.ResidueTerminalPairStamp
import Holant.ResiduePhaseBookRow

/-! The same pair of letters reads the recorded and angular slices.
The selection predicates are immaterial once the read and its inverse
have been recorded. -/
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

open Holant.Oracle.Modular.TerminalProjectors.VisitBranch

variable (v : Fin G.vertices)
  {I₀ I₁ : Type} [Fintype I₀] [DecidableEq I₀] [Nonempty I₀] [Fintype I₁] [DecidableEq I₁]
  (align : I₀ ≃ I₁)
  {P2 : n.scan.Selection.LabelsAt v → Prop}
  {P9 P10 P11 P12 : n.scan.Selection.Positions v → Prop}
  {P13 : ∀ a, P2 a → ∀ i, (n.scan.Selection.Row v a i ≃ I₀) → P9 i → Prop}
  {P14 : ∀ a, P2 a → ∀ j, (n.scan.Selection.Row v a j ≃ I₁) → P10 j → Prop}
  (stamp : PairCoordinates (n.scan.Selection.LabelsAt v) P2 (n.scan.Selection.Positions v) (n.scan.Selection.Positions v)
    (fun i j => i ≠ j)
    (fun a i => n.scan.Selection.Row v a i ≃ I₀)
    (fun a j => n.scan.Selection.Row v a j ≃ I₁)
    (fun a i j => PairRest (D := n.scan.Selection.Row v a) i j)
    P9 P10 P11 P12 P13 P14 (Matrix I₀ I₁ k) (Matrix I₀ I₀ k)
    (fun a i j diff first second slice pair => pair =
      (readPairColumn (D := n.scan.Selection.Row v a) i j diff (fun w => Descent.reduce n.place n.actualPrimal v
        (n.placement.viewed.word v a w)) slice).submatrix first.symm second.symm)
    (fun pair inv => pair.submatrix id align * inv = 1 ∧ inv * pair.submatrix id align = 1))

set_option maxHeartbeats 1250000 in
abbrev retained_stamp
    (live : n.scan.Selection.ketAt (n.scan.r.updated n.scan.adjusted book.original) v stamp.row ≠ 0) (scale : ℂ) :=
  book.aligned_retained_at v stamp.row live stamp.physicalI stamp.physicalJ
    stamp.physicalDifferent stamp.firstLetter.symm stamp.secondLetter.symm align
    stamp.slice stamp.pair stamp.pairBack stamp.pairOrigin stamp.pairInverse scale

set_option maxHeartbeats 1250000 in
abbrev angular_stamp
    (u : ∀ w,Channel.Filtration.Local.Directions (n.scan.r.localDirections w))
    (hu : n.Angular u) (scale : ℂ) :=
  n.aligned_angular_pair v stamp.row stamp.physicalI stamp.physicalJ
    stamp.physicalDifferent stamp.firstLetter.symm stamp.secondLetter.symm align
    stamp.slice stamp.pair stamp.pairBack stamp.pairOrigin stamp.pairInverse hu (scale := scale)

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
