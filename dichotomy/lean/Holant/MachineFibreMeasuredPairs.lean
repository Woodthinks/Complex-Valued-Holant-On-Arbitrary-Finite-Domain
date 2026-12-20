import Holant.MachineFibreBookedSlot
import Holant.MachineFibrePanelPairs
import Holant.ScalarCoverChoiceCoefficients

/-! A fixed occupied selection shares its native lifts, route sites and guide at all visits. The remaining trace identities refer to those choices on both orientations. -/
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

structure MeasuredSteps (q : A) (tiles :
    letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
    ∀ v,Fibre.TerminalComparison (filled₀ q) (Ω (base q)) v) : Prop where
  registered : (filled₀ q).LoadLive → (visits₀ q).RegisteredReturns (embed₀ q) perm₀
  first : letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
    ∀ i : (filled₀ q).Order,
    let s := (filled₀ q).ports (i,false)
    let u := Pairing.flip ((filled₀ q).ports (i,true))
    (visits₀ q).PureStep (embed₀ q) num (map₀ q) (lift₀ q) s u (fun a b =>
      (tiles i.1).localFactor.pure i.2 (number₀ q u b) (number₀ q s a))
  last : letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
    ∀ i : (filled₀ q).Order,
    let s := (filled₀ q).ports (i,true)
    let u := Pairing.flip ((filled₀ q).ports (i,false))
    (visits₀ q).PureStep (embed₀ q) num (map₀ q) (lift₀ q) s u (fun a b =>
      (tiles i.1).localFactor.pure i.2 (number₀ q s a) (number₀ q u b))

variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (limited : ∀ x,(heads.choiceSite bound joint selected x).Limited
    (heads.pointGuide (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) x) w)

local notation "route₀" => (heads.choicePanel bound joint width selected guide₀ limited)

def measuredPairs (q : A) (tiles :
    letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
    ∀ v,Fibre.TerminalComparison (filled₀ q) (Ω (base q)) v)
    (h : heads.MeasuredSteps bound joint book square selected step packet q tiles) :
    letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
    Fibre.PanelPairs (route₀ (base q)) q.val.2 tiles := by
  letI : Algebra (J (base q)) (Ω (base q)) := (θ (base q)).toRingHom.toAlgebra
  exact {
    D := D
    ambient := inferInstance
    n := (S (base q)).formalSize d
    t := d
    r := Fintype.card (D × D)
    site := (site₀ (base q)).completeAnchors (guide₀ (base q))
      (heads.rowLabel bound joint q) (heads.rowSector bound joint q)
    guide := guide₀ (base q)
    embed := embed₀ q
    «num» := Pauli.Sites.Selection.matrixAlphabet D
    actual := visits₀ q
    routing := heads.bookedRouting bound joint book square selected step q
    registered := h.registered
    trials := (site₀ (base q)).completeAnchors_trials (guide₀ (base q))
      (heads.rowLabel bound joint q) (heads.rowSector bound joint q) perm₀ q.val.2
    letters := letters₀ q
    finite := fun _ => inferInstance
    number := number₀ q
    lift := lift₀ q
    law := heads.bookedSlot_trace bound joint book square selected step q
    first := h.first
    last := h.last
  }

end Holant.Oracle.Modular.TerminalProjectors
