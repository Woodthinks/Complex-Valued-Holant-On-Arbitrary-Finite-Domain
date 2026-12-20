import Holant.ResidueRegisteredPanel
import Holant.MachineFibrePointMarked
import Holant.ResidueTerminalReachRead

/-! The numbered vertex of a marked head is readable from the same code used for line queries. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Many.Restart
  Pauli Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Holant.Alphabet D} {T : Integral.Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]

  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G:=G x) (K:=K x) (Ω:=Ω x) (b:=b) (M:=M)
    (L:=L) (E:=E) (z x).2}
  {scan : TerminalScan (ρ:=ρ) (e:=e) (i₀:=i₀) (enc:=enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l:=l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local instance : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩


open Channel Channel.Filtration.Physical Oracle.Chart.JointFrame Oracle.Chart.Transfer Oracle.Chart.Weyl
local notation "Head" => Data.HeadRequest S
local notation "source₀" => (Data.wireIndex S).inspect enc

open Oracle.Propagation
local notation "origin" => (fun w : heads.MarkedHead => w.val.1.1)
local notation "index₀" => (Data.terminalPointIndex («S» := S) (a := d) (b := d))
local notation "point₀" => (Data.TerminalPoint S d d)
local notation "label₀" => (fun x => Relay.Label D (J x))

def markedAddress (w : heads.MarkedHead) : point₀ (origin w) :=
  ((finProdFinEquiv ((S (origin w)).wires.order w.val.1.2,w.val.2.1),false),w.val.2.2)

omit [∀ x,Fintype (J x)] in
theorem markedAddress_read (data : Data.InputData enc S) :
    ((index₀).pull origin).Item false (fun _ => True) heads.markedCode heads.markedAddress := by
  let src (w : heads.MarkedHead) := source₀ w.val.1
  let slot (w : heads.MarkedHead) := Encoding.unary w.val.2.1.val
  let sec (w : heads.MarkedHead) := Encoding.unary w.val.2.2.val
  have headRead : Computes heads.markedCode src := Builds.first src (fun w => Encoding.push (slot w) (sec w))
  have tailRead : Computes heads.markedCode (fun w => Encoding.push (slot w) (sec w)) :=
    Builds.second src (fun w => Encoding.push (slot w) (sec w))
  have first : Counts heads.markedCode (fun w => ((S (origin w)).wires.order w.val.1.2).val) :=
    (Data.wireIndex S).element.read (fun w : heads.MarkedHead => w.val.1) headRead
  have last : Counts heads.markedCode (fun w => w.val.2.1.val) :=
    (Builds.first slot sec).read id tailRead
  have idx : Counts heads.markedCode (fun w => (heads.markedAddress w).1.1.val) := by
    apply ((first.mul (.const _ d)).add last).cong
    intro w
    change _ = w.val.2.1.val + d * ((S (origin w)).wires.order w.val.1.2).val
    rw [Nat.add_comm,Nat.mul_comm]
  have number : Tape heads.markedCode (fun _ => endCode) (fun w => (heads.markedAddress w).1) :=
    Tape.of_pair (show Tape heads.markedCode (fun _ => Tape.number) (fun w => (heads.markedAddress w).1.1) from idx)
      (Tape.of_bool (Known.const _ false))
  have block : Tape heads.markedCode (fun _ => Tape.number) (fun w => (heads.markedAddress w).2) :=
    (Builds.second slot sec).read id tailRead
  exact (Book.item (data.list_terminal_points.read origin heads.markedCode_origin)).mpr
    (number.of_pair block)

omit [∀ x,Fintype (J x)] in
theorem markedAddress_reached (live bond : Data.TerminalAlphabet.VisitRequest S d d → Prop)
    (start : ∀ x u,heads.pointFreeSeed live bond x (heads.encodePoint x u) ↔
      (model x).model.scan.Selection.starts ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u)
    (edge : ∀ x u v,heads.pointStep live bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (model x).model.scan.Selection.link ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase) u v)
    (w : heads.MarkedHead) :
    Oracle.Propagation.closure (heads.pointFreeSeed live bond (origin w))
      (heads.pointStep live bond (origin w)) (heads.markedAddress w) := by
  rcases w with ⟨⟨⟨x,c⟩,s,j⟩,marked⟩
  exact (heads.choiceHit_iff_reachable live bond x (fun _ => j)
    ((model x).model.scan.r.updated (model x).model.scan.adjusted (model x).model.phase)
    (start x) (edge x) (finProdFinEquiv ((S x).wires.order c,s),false)).mp
    ((heads.pointMarked_iff_hit x c s j).mp marked)

end Holant.Oracle.Modular.TerminalProjectors
