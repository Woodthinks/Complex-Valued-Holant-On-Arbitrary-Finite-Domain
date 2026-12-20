import Holant.MachineFibreNativeSlot
import Holant.MachineFibrePureCycles
import Holant.ScalarCoverChoiceLayout
import Holant.MachineFibreChoicePullback
import Holant.ScalarCoverTerminalLayout

/-! At a compact endpoint the retained bond witnesses a positive native alphabet. Its size is the displayed width of the pairing. -/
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
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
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
local notation "input₀" => (heads.bookInput book)
local notation "ends₀" => (fun q : A => Data.FormalEnd (S (base q)) d)
local notation "edge₀" => (fun q : A => heads.choiceEdge (base q) (pick q) (input₀ (base q)))

local notation "pure₀" => (fun q : A => End (layout₀ q).pureBook.entries.length)
local notation "formal₀" => (fun q : A => End.onWires (layout₀ q).pureEmbedding)
local notation "wire₀" => (fun q : A => (S (base q)).formalWire ∘ (formal₀ q))
local notation "slot₀" => (fun q : A => (S (base q)).formalSlot ∘ (formal₀ q))
local notation "value₀" => (fun q : A => (pick q) ∘ (wire₀ q))
local notation "nz₀" => (fun (q : A) (u : pure₀ q) => actual₀ q (wire₀ q u))
local notation "shape₀" => (fun (q : A) (u : pure₀ q) => heads.nativeShape joint (base q)
  (formal₀ q u) (value₀ q u) (nz₀ q u))
local notation "num" => Pauli.Sites.Selection.matrixAlphabet D

omit [DecidableEq D] [Nonempty D] in
include square in
theorem booked_large (x : X) : d < p x :=
  (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square x)

local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "books₀" => (fun q : A => book (base q))
local notation "large₀" => (fun z : A => booked_large square (base z))
local notation "degree₁" => ((proj₀).choiceFormalDegree (joint₀) pick actual₀)

set_option backward.isDefEq.respectTransparency true in
private abbrev bookedPureAt (q : A) (i : Fin ((S (base q)).formalSize d)) :=
  (proj₀).choiceJointLayout_pure (p := fun q : A => p (base q))
    (joint₀) pick actual₀ q (large₀)
    ((proj₀).bookInput books₀) ((proj₀).bookInput_flat books₀)
    (heads.active_occupied bound joint book square) i

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 50000 in
theorem booked_pure_live (q : A) (i : Fin ((S (base q)).formalSize d))
    (pure : (layout₀ q).pure i) : 0 < degree₁ q i :=
  ((heads.bookedPureAt bound joint book square q i).mp pure).1

set_option maxHeartbeats 35000 in
theorem booked_endpoint_degree (q : A) (s : ends₀ q) :
    let D₀ := S (base q)
    let w := D₀.formalWire s
    degree₁ q s.1 =
      (heads.nativeShape joint (base q) s (pick q w) (actual₀ q w) (D₀.formalSlot s)).val :=
  rfl

set_option maxHeartbeats 50000 in
theorem booked_positive (q : A) (u : pure₀ q) :
    0 < (shape₀ q u (slot₀ q u)).val :=
  lt_of_lt_of_eq (heads.booked_pure_live bound joint book square q (formal₀ q u).1
    ((layout₀ q).pureBook.order.symm u.1).property)
    (heads.booked_endpoint_degree bound joint q (formal₀ q u))

abbrev bookedLetters (q : A) (u : pure₀ q) :=
  heads.nativeLetters joint (base q) (formal₀ q u) (value₀ q u) (nz₀ q u)

def bookedNumber (q : A) (u : pure₀ q) :
    heads.bookedLetters bound joint book square q u ≃ Fin ((layout₀ q).pureDegree u.1) :=
  finCongr ((max_eq_right (heads.booked_positive bound joint book square q u)).trans
    (heads.booked_endpoint_degree bound joint q (formal₀ q u)).symm)

end Holant.Oracle.Modular.TerminalProjectors
