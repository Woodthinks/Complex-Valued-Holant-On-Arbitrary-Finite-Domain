import Holant.ResiduePhaseBookStamp
import Holant.MachineFibreReadWeights

/-! Reindexing a retained pair and transporting both of its row frames. -/
set_option quotPrecheck false
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

private theorem framed_reindex {X Y X' Y' : Type}
    [Fintype X] [Fintype Y] [Fintype X'] (l : X' ≃ X) (r : Y' ≃ Y) (w : X' ≃ Y')
    (A : Matrix X X ℂ) (Q : Matrix X Y ℂ) (B : Matrix Y Y ℂ) :
    A.submatrix l l * (Q.submatrix l r).submatrix id w * ((B.submatrix r r)ᵀ).submatrix w w =
      (A * Q * Bᵀ).submatrix l (w.trans r) := by
  change A.submatrix l l * Q.submatrix l (w.trans r) *
    (Bᵀ).submatrix (w.trans r) (w.trans r) = _
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]

private theorem read_framed_pair {X Y X' Y' k : Type} [Field k] (ν : Descent.Place k)
    [Fintype X] [Fintype Y] [Fintype X'] (l : X' ≃ X) (r : Y' ≃ Y) (w : X' ≃ Y')
    (A : Matrix X X ℂ) (Q : Matrix X Y ℂ) (B : Matrix Y Y ℂ) (N : Matrix X' X' k)
    (lift : ∃ c : ℂ,c ≠ 0 ∧ Along ν
      (c • (A.submatrix l l * (Q.submatrix l r).submatrix id w * ((B.submatrix r r)ᵀ).submatrix w w)) N) :
    Channel.Filtration.Link.Reads ν.A.subtype ν.reduce
      ((A * Q * Bᵀ).submatrix l (w.trans r)) N := by
  obtain ⟨c,_,P,u,v⟩ := lift
  exact ⟨P,c,u.trans (congrArg (fun M => c • M) (framed_reindex l r w A Q B)),v⟩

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


local notation "W₀" => n.scan.Selection
local notation "input" => (n.scan.r.updated n.scan.adjusted book.original)

abbrev retained_stamp_read
    (live : (W₀).ketAt input v stamp.row ≠ 0)
    {scale : ℂ} (scaleLive : scale ≠ 0)
    (paired : Change.Paired (scale • (W₀).ketAt input v stamp.row) stamp.physicalI stamp.physicalJ)
    (keptI : stamp.physicalI ∈ (W₀).retainedAt input v stamp.row)
    (keptJ : stamp.physicalJ ∈ (W₀).retainedAt input v stamp.row) :=
  read_framed_pair n.place stamp.firstLetter.symm stamp.secondLetter.symm align
    (rowFrame n.placement.slots v stamp.row stamp.physicalI).val paired.W
    (rowFrame n.placement.slots v stamp.row stamp.physicalJ).val
    (stamp.pair.submatrix id align)
    (book.retained_stamp v align stamp live scale scaleLive paired
      (((W₀).retained_iff _ _ _ _).mp keptI) (((W₀).retained_iff _ _ _ _).mp keptJ))

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
