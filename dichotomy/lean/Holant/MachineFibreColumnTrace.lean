import Holant.MachineFibreColumnRead
import Holant.MachineFibreColumnKey

/-! The numbered packet sees precisely the two varying letters of an oriented native column. -/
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
variable (packet : Data.PhysicalLayout.HeadPacketReads
    («S»:=fun q : {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q} =>
      (terminalData T G ρ e i₀ z) q.val.1)
    (fun q => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
    (l.pull (fun q => q.val.1)) (heads.activeLayout bound joint book square) (Fintype.card D))

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

local notation "coeff₀" => (heads.activeCoefficients bound joint book square packet)
local notation "filled₀" => (packet.filled (coeff₀))

attribute [local instance] VisitBranch.letterNonempty
local notation "firstAxis" => (fun (u : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) => sourceAxis heads joint u)
local notation "lastAxis" => (fun (u : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) => targetAxis heads joint u)

set_option maxHeartbeats 95000 in
omit [∀ x,DecidableEq (J x)] in
theorem column_trace (q : A) (s t : ends₀ q)
    (h : heads.visitOccupied live₀ (req₀ q s t)) (r : bond₀ (req₀ q s t))
    (i : (packet.fibre q).Order) (b : Bool)
    (left : s = (layout₀ q).pairEnd i.1 i.2 b)
    (right : Data.formalFlip t = (layout₀ q).pairEnd i.1 i.2 (!b))
    (first : VisitBranch.Input heads joint (shapeAt q s t h r))
    (ne : firstAxis (shapeAt q s t h r) first ≠ lastAxis (shapeAt q s t h r) first)
    (col : PairRest (D:=Letter (D:=D) (shapeAt q s t h r))
      (firstAxis (shapeAt q s t h r) first) (lastAxis (shapeAt q s t h r) first)) :
    packet.ColumnRead q i.1 coeff₀ i.2 b
      (readPairColumn _ _ ne (ket₀ q s t h r) col) (fun a => a.val) (fun c => c.val) := by
  let τ := shapeAt q s t h r
  let point := branch₀ q s t h r
  let k := pairWord (D:=Letter (D:=D) τ) (sourceAxis heads joint τ first) (targetAxis heads joint τ first) ne
  refine ⟨fun a c => digits₀ q s t h r (k.symm ((a,c),col)),?_,?_⟩
  · have move := visit_motion heads joint τ first point ne col
    rw [← left,← right]
    exact move
  · have owner : at₀ q s = (S (base q)).nodes.order.symm i.1 := by
      rw [left]
      exact (layout₀ q).pairEnd_site i.1 i.2 b
    exact fun a c => heads.column_key bound joint book square packet q s t h r
      i.1 owner (k.symm ((a,c),col))

end Holant.Oracle.Modular.TerminalProjectors
