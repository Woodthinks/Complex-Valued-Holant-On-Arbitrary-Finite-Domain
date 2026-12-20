import Holant.ScalarCoverChoiceTiles
import Holant.ScalarCoverBookedSupport

/-! The measured routing argument uses exactly the native support
of the selected occupied fibre. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1450000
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

variable (packet : Data.PhysicalLayout.HeadPacketReads
    («S»:=fun q : {q : Data.TerminalAlphabet.Queries heads.P bound // heads.choiceOccupied bound joint q} =>
      (terminalData T G ρ e i₀ z) q.val.1)
    (fun q => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound q.val)
    (l.pull (fun q => q.val.1)) (heads.activeLayout bound joint book square) (Fintype.card D))

open Quadratic.Mixed.WeylNetwork
attribute [local instance] Quadratic.Mixed.portFinite Quadratic.Mixed.portDecidable

local notation "coeff₀" => (heads.activeCoefficients bound joint book square packet)
local notation "filled₀" => (packet.filled (coeff₀))
local notation "reads₀" => (∀ q : A,∀ i,
    let k := ((layout₀) q).registeredPlace i
    heads.pointRead joint ⟨base q,k.1⟩ k.2 ⟨pick q k.1, actual₀ q k.1⟩ (packet.line q i))

local notation "sector₀" => (heads.activeSector bound joint book square)

theorem active_registered_support (reads : (reads₀)) (q : A) (hlive : ((filled₀) q).LoadLive) :
    let s := (sector₀) q
    let n := (model (base q)).model
    let B := n.placement.viewed
    let edge := fun _ : Fin (G (base q)).edges => Equiv.refl Unit
    (∑ y : B.KeptWord edge s.occupation, ∏ u : Unit × Fin (G (base q)).vertices,
      n.place.reduce (s.entries.reg u (B.keptRow edge s.occupation s.compatible n.restart.aligned y u))) ≠ 0 :=
  (proj₀).booked_registered_support (joint₀) (books₀) pick actual₀ q (large₀) (occupied₀)
    ((sector₀) q) (square₀) packet (heads.active_point_reads bound joint book square packet reads q) hlive

end Holant.Oracle.Modular.TerminalProjectors
