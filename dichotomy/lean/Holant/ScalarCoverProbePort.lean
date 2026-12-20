import Holant.ScalarCoverProbeTape
import Holant.ScalarCoverProbeRead
import Holant.MachineFibreQueryPacket
import Holant.MachineRegisteredPointExpectation

/-! Reading the ordered action at a physical port. The selected column
can change from instance to instance; the proof and reader both use
the same numerical column for each selected letter. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := L) (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D


open Data.TerminalLineAlphabet Oracle.Chart.Weyl Oracle.Chart.Transfer Pauli.Sites.Selection
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
variable (panel : heads.PointPanel) {w : ℕ} (bound : Fintype.card D ≤ w)

  (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (data : Data.InputData enc (terminalData T G ρ e i₀ z))
  (ops : l.RingOps false (fun _ => True) enc)
  (countRead : ∀ {Y : Type} {code : Y → Word} (r : Y → X)
    (k : ∀ y,(terminalData T G ρ e i₀ z (r y)).C × Fin (Fintype.card D)),
    Computes code (fun y => enc (r y)) → Read code
      (fun y => registerBook («S» := terminalData T G ρ e i₀ z) (a := Fintype.card D) (r y)) k →
    ∀ i,Counts code (fun y => heads.pointCount (r y) (k y).1 (k y).2 i))

variable {Y : Type} {code : Y → Oracle.Word}
  (r : Y → X) (c : ∀ y,(terminalData T G ρ e i₀ z (r y)).C)
  (q : ∀ y,heads.PointBlocks (r y)) (u : ∀ y,heads.PointLines (r y))
  (hr : Computes code (fun y => enc (r y)))
  (hc : Read code (fun y => (terminalData T G ρ e i₀ z (r y)).wires) c)
  (hq : Tape code (fun y => (Data.TerminalAlphabet.sort heads.P bound (r y)).schema.row) q)
  (hu : Tape code
    (fun y => (sort (l:=(Fintype.card D)^2) heads.P heads.pointCount width (r y)).schema.row) u)

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
include data ops countRead hr hc hq hu in
theorem probeAt_read (side : Y → Bool) (hs : Tests code side) (t : Fin d) :
    MatRead code (l.pull r) (fun y =>
      probeFace (side y) (heads.probeAt panel bound (r y) (q y) (u y) (c y,t))) := by
  let query (y : Y) : Data.TerminalAlphabet.Queries heads.P bound := ⟨r y,q y⟩
  let k (y : Y) := (c y,t)
  let j (y : Y) : Cut.Used (heads.P ⟨r y,c y⟩) :=
    ⟨Data.TerminalAlphabet.chosen heads.P bound (query y) (c y),
      Data.TerminalAlphabet.chosen_live heads.P bound (query y) (c y)⟩
  let pos (y : Y) := heads.pointCount_positive (r y) (c y) t (j y).val
  let number (y : Y) := selectedPacketTotal (l:=d^2) heads.P heads.pointCount bound
    (query y) (k y) (u y (k y)) (pos y)
  have ask : Computes code
      (fun y => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound (query y)) :=
    hr.field hq.build
  have hk : Read code (fun y => registerBook («S»:=S) (a:=d) (r y)) k :=
    Book.pair hc (show Read code (fun _ => Book.fin d) (fun _ => t) from Builds.const _ _)
  have ordinal : Counts code (fun y => (number y).val) :=
    read_selectedPacketTotalAtRow (l:=d^2) heads.P heads.pointCount data ops heads.pRead
      countRead bound width query k u ask hk hu pos
  have source : Computes code (fun y => (Data.wireIndex S).inspect enc ⟨r y,c y⟩) :=
    (Data.wireIndex S).call hr (Book.listed (data.wires.read r hr) hc)
  have letters := heads.querySector_read bound data ops query c ask hc
  have read : MatRead code (l.pull r)
      (fun y => heads.probeAt panel bound (r y) (q y) (u y) (k y)) :=
    panel.read (fun y => ⟨r y,c y⟩) t j number source letters ordinal
  intro a b
  exact hs.branch (fun z y => Encoding.unary
      (l.slot (r y) (probeFace z (heads.probeAt panel bound (r y) (q y) (u y) (k y)) a b)).val)
    (fun z => by cases z; exact read a b; exact read b a)

omit [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] in
include data ops countRead hr hc hq hu in
theorem probePort_read (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
    {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] (large : ∀ x,d < p x)
    (codes : ∀ x,heads.DirectCodes x)
    (side : Y → Bool) (hs : Tests code side)
    (aligned : ∀ y t,SameSector (l:=d^2) heads.P heads.pointCount bound
      ⟨r y,q y⟩ (c y,t) (u y (c y,t))) :
    ∃ B : ∀ y,Matrix D D (J (r y)),MatRead code (l.pull r) B ∧ ∀ y,
      ProbeLift (model (r y)).model.place (θ (r y)).toRingHom
        (probeFrame (side y) (terminalFrame model ⟨r y,c y⟩))
        (Many.Local.faceAction (side y) (heads.pointProduct (r y) (pop _)
          (heads.permuteRow (r y) (pop _) (panel.line _) (u y)) (c y))) (B y) := by
  let Q (t : Fin d) (y : Y) := probeFace (side y)
    (heads.probeAt panel bound (r y) (q y) (u y) (c y,t))
  let line (y : Y) := heads.permuteRow (r y) (pop _) (panel.line _) (u y)
  let A (y : Y) (t : Fin d) := heads.pointAction (r y) (c y,t)
    (heads.pointNameEquiv (r y) (pop _) (c y,t) (line y (c y,t)))
  exact probe_column_list (ops.read r hr) (fun y => (model (r y)).model.place)
    (fun y => (θ (r y)).toRingHom) (fun y => terminalFrame model ⟨r y,c y⟩) side Q A
    (List.finRange d)
    (heads.probeAt_read panel bound width data ops countRead r c q u hr hc hq hu side hs)
    (fun t y => heads.probeAt_measure panel bound (r y) (pop _) (q y) (u y)
      (c y,t) (large _) (codes _) (aligned y t) (side y))

end Holant.Oracle.Modular.TerminalProjectors
