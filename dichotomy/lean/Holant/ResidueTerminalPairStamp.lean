import Holant.ResidueTerminalGaugeSpec

/-! The data used to construct a pure numerical key, retained together
with the physical row, selected slice and product gauge. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Oracle.Transfer Descent Many.Restart Pauli Pauli.Sites.Selection Change UniformNormalMenus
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

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := bookPalette D b M N) (E := bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
variable [∀ x,Algebra (J x) (Ω x)] [∀ x,IsScalarTower (K x) (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x) (small : ∀ x,(Fintype.card D) < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)

local notation "Z" => (PureInput heads joint t)
local notation "i" => (sourceAxis heads joint t first)
local notation "j" => (targetAxis heads joint t first)

variable (different : (sourceAxis heads joint t first) ≠ (targetAxis heads joint t first)) (align : Letter (D := D) t (sourceAxis heads joint t first) ≃ Letter (D := D) t (targetAxis heads joint t first))

set_option genSizeOf false in
set_option genInjectivity false in
structure PairCoordinates
    (P1 : Type)
    (P2 : ∀ (_ : P1), Prop)
    (P3 : Type)
    (P4 : Type)
    (P5 : ∀ (_ : P3) (_ : P4), Prop)
    (P6 : ∀ (_ : P1) (_ : P3), Type)
    (P7 : ∀ (_ : P1) (_ : P4), Type)
    (P8 : ∀ (_ : P1) (_ : P3) (_ : P4), Type)
    (P9 : ∀ (_ : P3), Prop)
    (P10 : ∀ (_ : P4), Prop)
    (P11 : ∀ (_ : P3), Prop)
    (P12 : ∀ (_ : P4), Prop)
    (P13 : ∀ (row : P1) (_ : P2 row) (physicalI : P3) (_ : P6 row physicalI) (_ : P9 physicalI), Prop)
    (P14 : ∀ (row : P1) (_ : P2 row) (physicalJ : P4) (_ : P7 row physicalJ) (_ : P10 physicalJ), Prop)
    (P15 : Type)
    (P16 : Type)
    (P17 : ∀ (row : P1) (physicalI : P3) (physicalJ : P4) (_ : P5 physicalI physicalJ) (_ : P6 row physicalI) (_ : P7 row physicalJ) (_ : P8 row physicalI physicalJ) (_ : P15), Prop)
    (P18 : ∀ (_ : P15) (_ : P16), Prop) where
  row : P1
  labels : P2 row
  physicalI : P3
  physicalJ : P4
  physicalDifferent : P5 physicalI physicalJ
  firstLetter : P6 row physicalI
  secondLetter : P7 row physicalJ
  slice : P8 row physicalI physicalJ
  physicalSource : P9 physicalI
  physicalTarget : P10 physicalJ
  physicalStart : P11 physicalI
  physicalFinish : P12 physicalJ
  firstLetter_eq : P13 row labels physicalI firstLetter physicalSource
  secondLetter_eq : P14 row labels physicalJ secondLetter physicalTarget
  pair : P15
  pairBack : P16
  pairOrigin : P17 row physicalI physicalJ physicalDifferent firstLetter secondLetter slice pair
  pairInverse : P18 pair pairBack

/-- The two physical ports and one selected slice in their specified coordinates.
The arguments are the projections of the original input. This keeps
the dependent row and slice types identical to those of the cut. -/
abbrev PhysicalPairStamp (v : Z) :=
  PairCoordinates
    (((model ((v.val.val.val.val).origin)).model.scan.Selection).LabelsAt (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1))
    (fun row => (heads.visitPhysicalRows (v.val.val.val.val) row).val = (v.val.val.val.val).labels)
    (((model ((v.val.val.val.val).origin)).model.scan.Selection).Positions (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1))
    (((model ((v.val.val.val.val).origin)).model.scan.Selection).Positions (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1))
    (fun physicalI physicalJ => physicalI ≠ physicalJ)
    (fun row physicalI => ((model ((v.val.val.val.val).origin)).model.scan.Selection).Row (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1) row physicalI ≃ Letter (D := D) t i)
    (fun row physicalJ => ((model ((v.val.val.val.val).origin)).model.scan.Selection).Row (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1) row physicalJ ≃ Letter (D := D) t j)
    (fun row physicalI physicalJ => PairRest (D := ((model ((v.val.val.val.val).origin)).model.scan.Selection).Row (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1) row) physicalI physicalJ)
    (fun physicalI => physicalAxis heads joint t v.val physicalI.1 physicalI.2 = i)
    (fun physicalJ => physicalAxis heads joint t v.val physicalJ.1 physicalJ.2 = j)
    (fun physicalI => (v.val.val.val.val).start =
        routeFormalEnd (model := model) ((v.val.val.val.val).origin) ⟨⟨(((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1),physicalI.1⟩,physicalI.2⟩)
    (fun physicalJ => Data.formalFlip (v.val.val.val.val).finish =
        routeFormalEnd (model := model) ((v.val.val.val.val).origin) ⟨⟨(((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1),physicalJ.1⟩,physicalJ.2⟩)
    (fun row labels physicalI firstLetter physicalSource => firstLetter =
        (physicalAxisLetter heads joint t v.val row labels (large ((v.val.val.val.val).origin)) physicalI).trans
          (Equiv.cast (congrArg (Letter (D := D) t) physicalSource)))
    (fun row labels physicalJ secondLetter physicalTarget => secondLetter =
        (physicalAxisLetter heads joint t v.val row labels (large ((v.val.val.val.val).origin)) physicalJ).trans
          (Equiv.cast (congrArg (Letter (D := D) t) physicalTarget)))
    (Matrix (Letter (D := D) t i) (Letter (D := D) t j) (Ω ((v.val.val.val.val).origin)))
    (Matrix (Letter (D := D) t i) (Letter (D := D) t i) (Ω ((v.val.val.val.val).origin)))
    (fun row physicalI physicalJ physicalDifferent firstLetter secondLetter slice pair => pair = (readPairColumn physicalI physicalJ physicalDifferent (fun w =>
        Descent.reduce (model ((v.val.val.val.val).origin)).model.place (model ((v.val.val.val.val).origin)).model.actualPrimal (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1)
          ((model ((v.val.val.val.val).origin)).model.placement.viewed.word (((S ((v.val.val.val.val).origin)).formalIncidence (v.val.val.val.val).start).1) row w)) slice).submatrix
            firstLetter.symm secondLetter.symm)
    (fun pair pairBack => pair.submatrix id align * pairBack = 1 ∧ pairBack * pair.submatrix id align = 1)

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
