import Holant.ResiduePhaseStampPacking
import Holant.ResidueTerminalVisitLabelsPhysical
import Holant.ResidueTerminalPairStamp
import Holant.ResidueTerminalVisitBranchPure

/-! Store both ends of a physical pair, the selected pivot and the
rank-one cut.  The common shape fixes which two axes are queried. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
open Oracle.Transfer UniformNormalMenus

section

variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "view" => (model root).model.placement.viewed

variable (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin)) (live : heads.visitCompressedLive joint (q.val.val.val))

abbrev pack_at_input (i j : Axis (D := D) t)
    (align : Letter (D := D) t i ≃ Letter (D := D) t j) :=
  PairCoordinates.from_cut
    ((W).LabelsAt v)
    (fun row => (heads.visitPhysicalRows (request) row).val = (request).labels)
    ((W).Positions v)
    ((W).Positions v)
    (fun physicalI physicalJ => physicalI ≠ physicalJ)
    (fun row physicalI => (W).Row v row physicalI ≃ Letter (D := D) t i)
    (fun row physicalJ => (W).Row v row physicalJ ≃ Letter (D := D) t j)
    (fun row physicalI physicalJ => PairRest (D := (W).Row v row) physicalI physicalJ)
    (fun physicalI => physicalAxis heads joint t q physicalI.1 physicalI.2 = i)
    (fun physicalJ => physicalAxis heads joint t q physicalJ.1 physicalJ.2 = j)
    (fun physicalI => (request).start =
        routeFormalEnd (model := model) root ⟨⟨v,physicalI.1⟩,physicalI.2⟩)
    (fun physicalJ => Data.formalFlip (request).finish =
        routeFormalEnd (model := model) root ⟨⟨v,physicalJ.1⟩,physicalJ.2⟩)
    (fun row labels physicalI firstLetter physicalSource => firstLetter =
        (physicalAxisLetter heads joint t q row labels large physicalI).trans
          (Equiv.cast (congrArg (Letter (D := D) t) physicalSource)))
    (fun row labels physicalJ secondLetter physicalTarget => secondLetter =
        (physicalAxisLetter heads joint t q row labels large physicalJ).trans
          (Equiv.cast (congrArg (Letter (D := D) t) physicalTarget)))
    (Matrix (Letter (D := D) t i) (Letter (D := D) t j) (Ω root))
    (Matrix (Letter (D := D) t i) (Letter (D := D) t i) (Ω root))
    (fun row physicalI physicalJ physicalDifferent firstLetter secondLetter slice pair => pair = (readPairColumn physicalI physicalJ physicalDifferent (fun w =>
        Descent.reduce (model root).model.place (model root).model.actualPrimal v
          ((view).word v row w)) slice).submatrix
            firstLetter.symm secondLetter.symm)
    (fun B C => B.submatrix id align * C = 1)
    (fun B C => C * B.submatrix id align = 1)
    (fun B (base : Config (D := D) t) => B (base i) (base j) ≠ 0)
    (fun row labels B =>
      let g := fun y => Descent.reduce (model root).model.place (model root).model.actualPrimal
        v
        ((view).word v row
          ((physicalRowEquiv heads joint t q row labels large).symm y))
      ∀ x y : Config (D := D) t,(∀ k,k ≠ i → k ≠ j → x k = y k) →
        g x * B (y i) (y j) = g y * B (x i) (x j))
    (heads.visit_compressed_physical_row joint (request) live)

end
end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
