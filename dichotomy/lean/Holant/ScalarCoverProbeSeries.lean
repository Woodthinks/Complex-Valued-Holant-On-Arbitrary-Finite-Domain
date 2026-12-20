import Holant.ScalarCoverProbeFamily
import Holant.ScalarCoverProbeNumeric
import Holant.ScalarCoverProbePort

/-! Uniformly read the sector and action at every incidence requested
by a local test. A second query at a port uses the same chosen column. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical
attribute [local instance] ClassicalSum.tupleSort ClassicalSum.Family.tupleEq

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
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
  (r : Y → X) (v : ∀ y,(terminalData T G ρ e i₀ z (r y)).W)
  (q : ∀ y,heads.PointBlocks (r y)) (u : ∀ y,heads.PointLines (r y))
  (hr : Computes code (fun y => enc (r y)))
  (hv : Read code (fun y => (terminalData T G ρ e i₀ z (r y)).nodes) v)
  (hq : Tape code (fun y => (Data.TerminalAlphabet.sort heads.P bound (r y)).schema.row) q)
  (hu : Tape code
    (fun y => (sort (l:=(Fintype.card D)^2) heads.P heads.pointCount width (r y)).schema.row) u)


open Channel.Filtration.Physical
local notation "pick₁" => (fun y => Data.TerminalAlphabet.chosen heads.P bound ⟨r y,q y⟩)

include data ops hr hv hq in
theorem probeCuts_read :
    Data.ProbePorts code (l.pull r) (S ∘ r) v
      (fun y => heads.probeCut (r y) (pick₁ y) (v y)) := by
  intro Z src s i hs hi
  let base := r ∘ s
  let c (z : Z) := edge (S (base z)).pin (v (s z)) (i z)
  let qry (z : Z) : Data.TerminalAlphabet.Queries heads.P bound := ⟨base z,q (s z)⟩
  have know := hr.read s hs
  obtain ⟨wire,side⟩ := data.pin base (fun z => v (s z)) i know (hv.read s hs) hi
  have ask : Computes src (fun z => Data.TerminalAlphabet.choiceCode (enc:=enc) heads.P bound (qry z)) :=
    know.field (hq.read s hs).build
  have sector := heads.querySector_read bound data ops qry c ask wire
  let head (z : Z) : Data.HeadRequest S := ⟨base z,c z⟩
  have named : Computes src (fun z => (Data.wireIndex S).inspect enc (head z)) :=
    (Data.wireIndex S).call know (Book.listed (data.wires.read base know) wire)
  intro a b
  exact (side.map₂ sector Prod.mk).branch
    (fun j z => Encoding.unary (l.slot (base z)
      (probeMask j.1 (heads.P (head z) j.2) a b)).val)
    (fun ⟨s,j⟩ => by
      have raw := (heads.pRead j).read head named
      cases s
      · exact raw a b
      · exact raw b a)

include data ops countRead hr hv hq hu in
theorem probeSeries_read (pop : ∀ x c,0 < (Data.TerminalAlphabet.labels heads.P ⟨x,c⟩).length)
    {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] (large : ∀ x,d < p x)
    (codes : ∀ x,heads.DirectCodes x)
    (aligned : ∀ y,heads.siteAligned (r y) bound (q y) (u y) (v y)) :
    ∃ R : ∀ y,ports (G (r y)) (v y) → Matrix D D (J (r y)),
      Data.ProbePorts code (l.pull r) (S ∘ r) v R ∧ ∀ y,
        ProbesAt (model:=model) (θ:=θ) (r y) (v y) (R y)
          (heads.pointProduct (r y) (pop _) (heads.permuteRow (r y) (pop _) (panel.line _) (u y))) := by
  let op := fun y => heads.pointProduct (r y) (pop _)
    (heads.permuteRow (r y) (pop _) (panel.line _) (u y))
  let P := fun y (i : ports (G (r y)) (v y)) (B : Matrix D D (J (r y))) =>
    let e := Many.ends (G (r y)) ⟨v y,i⟩
    ProbeLift (model (r y)).model.place (θ (r y)).toRingHom
      (probeFrame e.2 (terminalFrame model ⟨r y,e.1⟩))
      (Many.Local.faceAction e.2 (op y e.1)) B
  refine Data.probePorts_exists (e:=l.pull r) (data.read r hr) hv P ?_
  intro Z src s i hs hi
  let base := r ∘ s
  have know := hr.read s hs
  obtain ⟨wire,side⟩ := data.pin base (fun z => v (s z)) i know (hv.read s hs) hi
  exact heads.probePort_read panel bound width data ops countRead base
    (fun z => edge (S (base z)).pin (v (s z)) (i z)) (fun z => q (s z)) (fun z => u (s z))
    know wire (hq.read s hs) (hu.read s hs) pop large codes _ side
    (fun z t => aligned (s z) (i z) t)

end Holant.Oracle.Modular.TerminalProjectors
