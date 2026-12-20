import Holant.MachineFibreBookedAgreement
import Holant.MachineFibreBookedCount
import Holant.MachineFibreChoicePanel
import Holant.MachineFibreMixedRouting
import Holant.MachineFibreChoicePullback

/-! The selected visits follow the compact pairing on unregistered wires and preserve registration elsewhere. -/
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

def bookedVisits (q : A) :
    ActualVisits ((site₀ (base q)).completeAnchors (guide₀ (base q))
      (heads.rowLabel bound joint q) (heads.rowSector bound joint q)) (guide₀ (base q)) q.val.2 :=
  heads.rowVisits bound joint bond₀ selected step square q (heads.booked_agreement bound joint book (heads.booked_bond joint book square) q)

local notation "visits₀" => (heads.bookedVisits bound joint book square selected step)

set_option maxHeartbeats 95000 in
omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
private theorem booked_bond_ends (q : A) (u v : ends₀ q) :
    (heads.activeBondLayout bound joint book square q).bond u v ↔
      edge₀ q u v ∧ ¬hit₀ q u ∧ ¬hit₀ q v := by
  have edge := heads.pull_choiceEdge base (heads.activeOrigin bound joint) q (pick q) (input₀ (base q))
  have hit := heads.pull_choiceHit base (heads.activeOrigin bound joint) q (pick q) (input₀ (base q))
  exact and_congr (edge u v) (and_congr (not_congr (hit u)) (not_congr (hit v)))

set_option maxHeartbeats 130000 in
def bookedRouting (q : A) :
    (visits₀ q).CyclicRouting (layout₀ q).purePairing (layout₀ q).pureEmbedding :=
  (heads.activeBondLayout bound joint book square q).cyclicRouting (visits₀ q) (edge₀ q) (hit₀ q)
    (fun _ _ h => heads.choiceEdge_symm (base q) (pick q) (input₀ (base q)) h)
    (heads.pointRule live₀ bond₀ (base q)) (heads.point_representative live₀ bond₀ (base q))
    (heads.booked_predictable joint book (heads.booked_bond joint book square) (base q))
    (fun s t => (heads.booked_row_edge bound joint book (heads.booked_bond joint book square) q s t).mp)
    (fun s t => (heads.booked_row_edge bound joint book (heads.booked_bond joint book square) q s t).symm)
    (heads.booked_bond_ends bound joint book square q)
    (fun _ _ h => heads.choiceEdge_hit (base q) (pick q) (input₀ (base q)) h)

end Holant.Oracle.Modular.TerminalProjectors
