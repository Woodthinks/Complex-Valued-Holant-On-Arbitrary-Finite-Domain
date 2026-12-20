import Holant.ScalarCoverChoiceActive
import Holant.ScalarCoverChoiceLive
import Holant.ResidueTerminalBookLayout

/-! The occupied choice tape directly indexes the genuine ordered
physical layout. No local occupation oracle is used. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 480000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  UniformNormalMenus Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=bookPalette D b M N) (E:=bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : Fintype.card D ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
      (l.pull Sigma.fst) heads.P heads.guardedSlot)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "A" => {q : Q // heads.choiceOccupied bound joint q}
local notation "code" => (fun q : A => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
local notation "base" => (fun q : A => q.val.1)
local notation "pick" => (fun q : A => Data.TerminalAlphabet.chosen heads.P bound q.val)
local notation "actual₀" => (fun q : A => Data.TerminalAlphabet.chosen_live heads.P bound q.val)

local notation "proj₀" => (heads.activeProjectors bound joint)
local notation "joint₀" => (heads.activeJoint bound joint)

variable (book : ∀ x,NormalBook (model x).model) [∀ x,CharP (Ω x) (p x)]
  (square : ∀ x,(Fintype.card D)^2 < p x)

local notation "books₀" => (fun q : A => book (base q))
local notation "large₀" => (fun q : A => show d < p (base q) from by
  have pos : 0 < d := Fintype.card_pos
  nlinarith [square (base q)])


omit [∀ x,Fintype (J x)] in
include square in
theorem active_occupied (q : A) :
    ∀ v,(model (base q)).model.scan.Selection.ketAt (heads.bookInput book (base q)) v
      (heads.choiceLocalRow (base q) (pick q) (actual₀ q) v) ≠ 0 :=
  ((proj₀).booked_choice_live_iff (joint₀) (books₀) pick actual₀ q (square (base q))).mp
    (heads.activeChoiceLive bound joint q)

def activeBondLayout (q : A) : Data.BondLayout (S (base q)) d :=
  (proj₀).choiceJointLayout (joint₀) pick actual₀ (large₀)
    ((proj₀).bookInput (books₀)) ((proj₀).bookInput_flat (books₀))
    (heads.active_occupied bound joint book square) q

abbrev activeLayout (q : A) : Data.PhysicalLayout (S (base q)) d :=
  (heads.activeBondLayout bound joint book square q).layout

end Holant.Oracle.Modular.TerminalProjectors
