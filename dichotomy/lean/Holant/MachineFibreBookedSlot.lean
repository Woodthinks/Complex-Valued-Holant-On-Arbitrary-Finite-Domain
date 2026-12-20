import Holant.MachineFibreBookedShape
import Holant.MachineFibreBookedRouting
import Holant.MachineFibrePureTrace

/-! Each compact endpoint uses the same searched shape and the same sector as its physical visit. -/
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
local notation "pure₀" => (fun q : A => End (layout₀ q).pureBook.entries.length)
local notation "formal₀" => (fun q : A => End.onWires (layout₀ q).pureEmbedding)
local notation "wire₀" => (fun q : A => (S (base q)).formalWire ∘ (formal₀ q))
local notation "slot₀" => (fun q : A => (S (base q)).formalSlot ∘ (formal₀ q))
local notation "value₀" => (fun q : A => (pick q) ∘ (wire₀ q))
local notation "nz₀" => (fun (q : A) (u : pure₀ q) => actual₀ q (wire₀ q u))
local notation "shape₀" => (fun (q : A) (u : pure₀ q) => heads.nativeShape joint (base q)
  (formal₀ q u) (value₀ q u) (nz₀ q u))
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D

local notation "map₀" => (fun q : A => (θ (base q)).toRingHom)
local notation "letters₀" => (heads.bookedLetters bound joint book square)

def bookedSlot (q : A) (u : pure₀ q) :
    SlotLift ((visits₀ q).slotProjector (layout₀ q).pureEmbedding num (map₀ q) u) (letters₀ q u) :=
  heads.extendedSlot joint (base q) (formal₀ q u) (value₀ q u) (nz₀ q u)
    (heads.booked_positive bound joint book square q u) (booked_large square (base q))

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
theorem bookedSlot_trace (q : A) (u : pure₀ q) :
    (heads.bookedSlot bound joint book square selected step q u).TraceLaw :=
  heads.extendedSlot_trace joint (base q) (formal₀ q u) (value₀ q u) (nz₀ q u)
    (heads.booked_positive bound joint book square q u) (booked_large square (base q))

end Holant.Oracle.Modular.TerminalProjectors
