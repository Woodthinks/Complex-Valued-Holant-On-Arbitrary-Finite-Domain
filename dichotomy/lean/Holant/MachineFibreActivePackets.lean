import Holant.MachineFibreQueryPacket
import Holant.ScalarCoverChoiceLayout

/-! Populate the occupied layout by restricting measured projectors
to the positive slots of the selected joint shape. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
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

omit [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)] in
theorem active_degree (q : A) (i : Fin ((S (base q)).formalSize d)) :
    ((layout₀) q).degree i ≤ d := by
  let k := Data.PhysicalLayout.formalPlace (S (base q)) i
  exact Nat.le_of_lt_succ
    (joint.selectedShape ⟨base q,k.1⟩ (pick q k.1) (actual₀ q k.1) k.2).isLt

omit [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)] in
theorem active_width (q : A) : heads.QueryWidth bound joint q.val ((layout₀) q) := by
  intro i
  let g := (layout₀) q
  have pos : 0 < g.regDegree i :=
    g.retained_pos (g.regBook.order.symm i).val (g.regBook.order.symm i).property
  change g.regDegree i = max 1 (g.regDegree i)
  exact (max_eq_right pos).symm

variable (panel : heads.PointPanel)
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (ops : l.RingOps false (fun _ => True) enc)
  (countRead : ∀ {Z : Type} {src : Z → Oracle.Word} (t : Z → X)
    (pos : ∀ u,((terminalData T G ρ e i₀ z) (t u)).C × Fin (Fintype.card D)),
    Computes src (fun u => enc (t u)) → Read src (fun u => Data.TerminalLineAlphabet.registerBook
      («S» := terminalData T G ρ e i₀ z) (a := Fintype.card D) (t u)) pos →
    ∀ i,Counts src (fun u => heads.pointCount (t u) (pos u).1 (pos u).2 i))

def activePackets :
    Data.PhysicalLayout.HeadPacketReads («S» := fun q : A => S (base q)) code (l.pull base)
      (layout₀) d :=
  heads.queryPackets bound joint panel data ops countRead (Subtype.val : A → Q)
    (.identity _) (layout₀) (heads.active_width bound joint book square)

local notation "packet₀" => (heads.activePackets bound joint book square panel data ops countRead)

omit [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)] in
theorem active_packets_ordered (q : A) (i : Fin ((layout₀) q).regBook.entries.length) :
    (packet₀).count q (((layout₀) q).registeredPlace i) =
      heads.pointCount (base q) (((layout₀) q).registeredPlace i).1 (((layout₀) q).registeredPlace i).2
        (pick q (((layout₀) q).registeredPlace i).1) := rfl

omit [∀ x, Fintype (J x)] [∀ x, DecidableEq (J x)] in
theorem active_packets_read (q : A) (i : Fin ((layout₀) q).regBook.entries.length) :
    let k := ((layout₀) q).registeredPlace i
    heads.pointRead joint ⟨base q,k.1⟩ k.2 ⟨pick q k.1,actual₀ q k.1⟩ ((packet₀).line q i) := by
  let k := ((layout₀) q).registeredPlace i
  exact heads.pointPacketLine_correct joint panel ⟨base q,k.1⟩ k.2
    ⟨pick q k.1,actual₀ q k.1⟩ (heads.active_width bound joint book square q i)

end Holant.Oracle.Modular.TerminalProjectors
