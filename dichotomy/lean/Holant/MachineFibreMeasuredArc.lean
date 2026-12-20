import Holant.MachineFibreColumnTrace
import Holant.MachineFibreCompactRequest
import Holant.MachineFibreOrientedSample
import Holant.MachineFibreNumberedStep
import Holant.MachineFibreNumberedSource
import Holant.MachineFibreNumberedTarget
import Holant.MachineFibreChosenVisitKey
import Holant.MachineFibreMeasuredPairs
import Holant.MachineFibreTraceColumn

/-! Both directions of each pure pair use the very column returned by the selected native visit. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4800000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Oracle.Book UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N (coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]
  (square : ∀ x,(Fintype.card D)^2 < p x)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound (Subtype.val q))
local notation "base" => (fun q : A => Sigma.fst (Subtype.val q))
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound (Subtype.val q))
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound (Subtype.val q))
local notation "joint₀" => (heads.activeJoint bound joint)
local notation "layout₀" => (heads.activeLayout bound joint book square)

open Oracle.Transfer
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)
local notation "guide₀" => (heads.pointGuide live₀ bond₀)
local notation "input₀" => (heads.bookInput book)
local notation "ends₀" => (fun q : A => Data.FormalEnd (S (base q)) d)
local notation "req₀" => (fun q : A => heads.chosenVisit (base q) (pick q))
local notation "edge₀" => (fun q : A => heads.choiceEdge (base q) (pick q) (input₀ (base q)))
local notation "hit₀" => (fun q : A => heads.choiceHit (base q) (pick q) (input₀ (base q)))

open Channel.Filtration.Physical Oracle.Chart.Transfer
variable (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (step : heads.SelectedPureSteps joint (heads.visitNumericalBond joint) selected)
local notation "site₀" => (heads.choiceSite bound joint selected)
local notation "visits₀" => (heads.bookedVisits bound joint book square selected step)
variable (packet : Data.PhysicalLayout.HeadPacketReads
    («S»:=fun q : {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q} =>
      (terminalData T G ρ e i₀ z) q.val.1)
    (fun q => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
    (l.pull (fun q => q.val.1)) (heads.activeLayout bound joint book square) (Fintype.card D))

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

local notation "coeff₀" => (heads.activeCoefficients bound joint book square packet)
local notation "filled₀" => (packet.filled (coeff₀))
open Oracle.Routing Oracle.Blocks
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D
local notation "map₀" => (fun q : A => (θ (base q)).toRingHom)
local notation "letters₀" => (heads.bookedLetters bound joint book square)
local notation "embed₀" => (fun q : A => (layout₀ q).pureEmbedding)
local notation "number₀" => (heads.bookedNumber bound joint book square)
local notation "lift₀" => (heads.bookedSlot bound joint book square selected step)
local notation "perm₀" => (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D))

open Oracle.Chart.Weyl VisitBranch Channel.Filtration.Physical
local notation "at₀" => (fun (q : A) (s : ends₀ q) => ((S (base q)).formalIncidence s).1)
local notation "request₀" => (heads.columnRequest bound joint)
local notation "branch₀" => (heads.columnBranch bound joint)
local notation "shapeAt" => (heads.columnShape bound joint)
local notation "ket₀" => (fun (q : A) (s t : ends₀ q) (h : heads.visitOccupied live₀ (req₀ q s t))
    (r : bond₀ (req₀ q s t)) =>
  nativeKet heads joint (shapeAt q s t h r) (branch₀ q s t h r))
local notation "digits₀" => (fun (q : A) (s t : ends₀ q) (h : heads.visitOccupied live₀ (req₀ q s t))
    (r : bond₀ (req₀ q s t)) =>
  visitDigit heads joint (shapeAt q s t h r) (branch₀ q s t h r))
local notation "pure₀" => (fun q : A => End (layout₀ q).pureBook.entries.length)
local notation "formal₀" => (fun q : A => End.onWires (layout₀ q).pureEmbedding)
local notation "wire₀" => (fun q : A => (S (base q)).formalWire ∘ (formal₀ q))
local notation "slot₀" => (fun q : A => (S (base q)).formalSlot ∘ (formal₀ q))
local notation "value₀" => (fun q : A => (pick q) ∘ (wire₀ q))
local notation "nz₀" => (fun (q : A) (u : pure₀ q) => actual₀ q (wire₀ q u))
local notation "shape₀" => (fun (q : A) (u : pure₀ q) => heads.nativeShape joint (base q)
  (formal₀ q u) (value₀ q u) (nz₀ q u))

attribute [local instance] VisitBranch.letterNonempty

set_option maxHeartbeats 180000 in
omit [∀ x,DecidableEq (J x)] in
theorem measured_arc
    (traced :
      letI : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
      letI : ∀ x,IsScalarTower (K x) (J x) (Ω x) := fun x =>
        IsScalarTower.of_algebraMap_eq (fun a => ((θ x).commutes a).symm)
      ∀ u,VisitBranch.PureTraceAt heads joint square u (selected u))
    (q : A) (i : (filled₀ q).Order) (side : Bool)
    (tile : letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
      Fibre.TerminalComparison (filled₀ q) (Ω (base q)) i.1) :
    letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
    let s := (filled₀ q).ports (i,side)
    let t := Pairing.flip ((filled₀ q).ports (i,!side))
    (visits₀ q).PureStep (embed₀ q) num (map₀ q) (lift₀ q) s t
      ((filled₀ q).orientedEntry (number₀ q) i tile side) := by
  let _ : ∀ x,Algebra (J x) (Ω x) := fun x => (θ x).toRingHom.toAlgebra
  let _ : ∀ x,IsScalarTower (K x) (J x) (Ω x) := fun x =>
    IsScalarTower.of_algebraMap_eq (fun a => ((θ x).commutes a).symm)
  let s := (filled₀ q).ports (i,side)
  let t := Pairing.flip ((filled₀ q).ports (i,!side))
  have next : (layout₀ q).purePairing.advance s = t :=
    congrArg Pairing.flip ((filled₀ q).circle.turned i side)
  have req := heads.compact_request bound joint book square selected step q s t next
  have h := req.1
  have r := req.2
  let x := formal₀ q s
  let y := formal₀ q t
  let u := request₀ q x y h r
  let τ := shapeAt q x y h r
  let point := branch₀ q x y h r
  let small : ∀ z,d < p z := booked_large square
  refine (VisitBranch.TraceInput.columnWitness heads joint square τ (chosenInput heads joint u)
    (selected u) (traced u)).elim fun first fstData => fstData.elim fun ne neData =>
      neData.elim fun align pairData => pairData.elim fun column₀ colData =>
        colData.elim fun back specs => ?_
  have inverse := specs.1
  have formula := specs.2
  let R := readPairColumn (sourceAxis heads joint τ first) (targetAxis heads joint τ first) ne
    (nativeKet heads joint τ point) column₀
  refine (sourceSlot_native_numbered heads joint τ first small point
    (value₀ q s) (heads.chosenVisit_source (base q) (pick q) x y)
    (nz₀ q s) (heads.booked_positive bound joint book square q s)).elim fun g source => ?_
  refine (targetSlot_native_numbered heads joint τ first small point
    (value₀ q t) (heads.chosenVisit_target (base q) (pick q) x y h.1.1)
    (nz₀ q t) (heads.booked_positive bound joint book square q t)).elim fun l target => ?_
  have left : x = (layout₀ q).pairEnd i.1 i.2 side :=
    (layout₀ q).pureEmbedding_address i.1 i.2 side
  have right : Data.formalFlip y = (layout₀ q).pairEnd i.1 i.2 (!side) :=
    (Pairing.flip_flip (formal₀ q ((filled₀ q).ports (i,!side)))).trans
      ((layout₀ q).pureEmbedding_address i.1 i.2 (!side))
  have column := heads.column_trace bound joint book square packet q x y h r i side
    left right first ne column₀
  have sample := packet.oriented_sample q coeff₀ (number₀ q) i tile side R align back
    inverse.1 (fun a => a.val) (fun b => b.val) column g l source.1 target.1
  have transfer := (heads.chosen_visit_key bound joint book square selected step q x y h r).2.2
  exact (visits₀ q).pureStep_of_numbered (embed₀ q) num (map₀ q) (lift₀ q) s t
    (sourceSlot heads joint τ first small point) (targetSlot heads joint τ first small point)
    align g l source.2 target.2 R back inverse
    (transfer.trans (congrArg (fun k => k.2.2) formula))
    ((filled₀ q).orientedEntry (number₀ q) i tile side) sample

end Holant.Oracle.Modular.TerminalProjectors
