import Holant.ScalarCoverChoiceLayout
import Holant.ScalarCoverBookedAccess
import Holant.MachineFibreChoiceValue

/-! Reading the active layouts and their tensors from the original
input also identifies their exact scalar on the physical choice tape. -/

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
local notation "large₀" => (fun q : A =>
  (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans_lt (square (base q)))


local notation "occupied₀" => (heads.active_occupied bound joint book square)
local notation "layout₀" => (heads.activeLayout bound joint book square)
local notation "square₀" => (fun q : A => square (base q))
local notation "origin₀" => (heads.activeOrigin bound joint)

variable (packet : Data.PhysicalLayout.HeadPacketReads
    («S»:=fun q : {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q} =>
      (terminalData T G ρ e i₀ z) q.val.1)
    (fun q => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
    (l.pull (fun q => q.val.1)) (heads.activeLayout bound joint book square) (Fintype.card D))


abbrev activeCoefficients : packet.Coefficients :=
  (proj₀).bookedCoefficients (joint₀) (books₀) pick actual₀ (large₀) (occupied₀) packet

local notation "coeff₀" => (heads.activeCoefficients bound joint book square packet)

theorem active_filled_value (q : A) :
    (packet.filled (coeff₀) q).value = heads.choiceValue bound joint q.val :=
  (proj₀).booked_filled_value (joint₀) (books₀) pick actual₀ q (large₀) (occupied₀) packet

local instance activeCoefficientAlgebra (u : X) : Algebra (S u).K (J u) :=
  inferInstanceAs (Algebra (K u) (J u))

variable (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (extension : Extension.Indexed enc (Data.order (terminalData T G ρ e i₀ z)) l)
  (ops : l.RingOps false (fun _ => True) enc)
  {m : ℕ} (arity : ∀ x v,Fintype.card (((terminalData T G ρ e i₀ z) x).I v) ≤ m)

include data extension ops arity

omit [∀ x,Fintype (J x)] in
theorem active_bond_reads :
    Data.BondLayout.Reads code (heads.activeBondLayout bound joint book square) :=
  (proj₀).booked_layout_reads (joint₀) (books₀) pick actual₀ (large₀) (occupied₀) (square₀)
    (data.read base (origin₀)) (extension.read base (origin₀))
    (heads.active_read bound joint data ops) (ops.read base (origin₀))
    (fun q => arity (base q))

omit [∀ x,Fintype (J x)] in
theorem active_layout_reads : Data.PhysicalLayout.Reads code (layout₀) :=
  (heads.active_bond_reads bound joint book square data extension ops arity).physical

theorem active_coefficients_read : packet.ReadCoefficients (coeff₀) :=
  (proj₀).booked_coefficients_read (joint₀) (books₀) pick actual₀ (large₀) (occupied₀) packet
    (data.read base (origin₀)) (extension.read base (origin₀))
    (heads.active_bond_reads bound joint book square data extension ops arity)
    (heads.active_read bound joint data ops) (ops.read base (origin₀))

end Holant.Oracle.Modular.TerminalProjectors
