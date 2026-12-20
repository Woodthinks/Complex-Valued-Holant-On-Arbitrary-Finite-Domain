import Holant.ResidueTerminalVisitPhysicalPair

/-! Transport to the fixed axes of a shape branch. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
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
variable (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (q : Input heads joint t)
local notation "request" => q.val.val.val
local notation "root" => (request).origin
local notation "v" => (((S root).formalIncidence (request).start).1)
local notation "W" => (model root).model.scan.Selection
local notation "B" => (model root).model.placement.viewed

variable (book : ∀ x,NormalBook (model x).model)
  (a : ((model ((q.val.val.val).origin)).model.scan.Selection).LabelsAt ((((terminalData T G ρ e i₀ z) ((q.val.val.val).origin)).formalIncidence (q.val.val.val).start).1)) (labels : (heads.visitPhysicalRows (q.val.val.val) a).val = (q.val.val.val).labels)
  (large : (Fintype.card D) ^ 2 < p ((q.val.val.val).origin)) (live : heads.visitCompressedLive joint (q.val.val.val))
  (bond : heads.visitNumericalBond joint (q.val.val.val))

omit [∀ x,Fintype (J x)] in
include book live bond in
set_option maxHeartbeats 980000 in
theorem physical_pair_at (i j : Axis (D := D) t)
    (hi : sourceAxis heads joint t q = i) (hj : targetAxis heads joint t q = j)
    (align : Letter (D := D) t i ≃ Letter (D := D) t j) :
    let g : Config (D := D) t → Ω root := fun y =>
      Descent.reduce (model root).model.place (model root).model.actualPrimal v
        ((B).word v a ((physicalRowEquiv heads joint t q a labels large).symm y))
    ∃ (physicalI physicalJ : (W).Positions v) (different : physicalI ≠ physicalJ)
      (first : (W).Row v a physicalI ≃ Letter (D := D) t i) (second : (W).Row v a physicalJ ≃ Letter (D := D) t j)
      (slice : PairRest (D := (W).Row v a) physicalI physicalJ)
      (Q : Matrix (Letter (D := D) t i) (Letter (D := D) t j) (Ω root))
      (Qback : Matrix (Letter (D := D) t i) (Letter (D := D) t i) (Ω root)) (base : Config (D := D) t),
      physicalAxis heads joint t q physicalI.1 physicalI.2 = i ∧
      physicalAxis heads joint t q physicalJ.1 physicalJ.2 = j ∧
      Q = (readPairColumn physicalI physicalJ different (fun z =>
        Descent.reduce (model root).model.place (model root).model.actualPrimal v ((B).word v a z)) slice).submatrix
          first.symm second.symm ∧
      Q.submatrix id align * Qback = 1 ∧ Qback * Q.submatrix id align = 1 ∧
      Q (base i) (base j) ≠ 0 ∧
      (∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
        g x * Q (y i) (y j) = g y * Q (x i) (x j)) ∧
      ∃ (source : physicalAxis heads joint t q physicalI.1 physicalI.2 = i)
        (target : physicalAxis heads joint t q physicalJ.1 physicalJ.2 = j),
        (request).start = routeFormalEnd (model := model) root ⟨⟨v,physicalI.1⟩,physicalI.2⟩ ∧
        Data.formalFlip (request).finish =
          routeFormalEnd (model := model) root ⟨⟨v,physicalJ.1⟩,physicalJ.2⟩ ∧
        first = (physicalAxisLetter heads joint t q a labels large physicalI).trans
          (Equiv.cast (congrArg (Letter (D := D) t) source)) ∧
        second = (physicalAxisLetter heads joint t q a labels large physicalJ).trans
          (Equiv.cast (congrArg (Letter (D := D) t) target)) := by
  subst i
  subst j
  exact physical_pair_certificate_origin heads joint t q book a labels large live bond align

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
