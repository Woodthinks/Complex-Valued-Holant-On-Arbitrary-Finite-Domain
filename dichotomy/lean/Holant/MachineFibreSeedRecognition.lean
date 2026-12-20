import Holant.MachineFibreSeedReadout
import Holant.MachineFibrePointLabel

/-! A statement of the local numerical characterization required at the sources of line propagation. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Physical Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {enc : X → Word} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ} {E : Set ℂ}
  {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := L)
    (E := E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
local notation "src" => (fun q : heads.LiveVisit => code q.val)
local notation "node" => (fun q : heads.LiveVisit => ((S q.val.origin).formalIncidence q.val.start).1)
local notation "ports" => (fun q : heads.LiveVisit => (S q.val.origin).pos (node q))
local notation "length" => (fun q : heads.LiveVisit => (ports q).entries.length)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)


variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
local instance seedRecognitionAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))

local notation "root₀" => (fun q : heads.SourceLiveVisit => q.val.val.origin)
local notation "row₀" => (fun q : heads.SourceLiveVisit => q.val.val)
local notation "live₀" => (heads.visitCompressedLive joint)
local notation "bond₀" => (heads.visitNumericalBond joint)


def sourceUnpaired (q : Q) : Prop :=
  ∀ t : End ((S q.origin).formalSize d),
    let req : Q := ⟨q.origin,q.start,Data.formalFlip t,q.labels⟩
    (S q.origin).formalVisit req.start req.finish →
      ¬(heads.visitPortSectorsLive req ∧ heads.visitActive req ∧ bond₀ req)

def SeedRecognition (large : ∀ x,d < p x) : Prop :=
  ∀ t (first y : SeedBranch.Input heads joint t),
    let q := y.val.val.val
    live₀ q → heads.sourceUnpaired joint q → ∀ M₀ : Relay.Label D (J q.origin),
      SeedBranch.Readout heads joint t first large y M₀ ↔
        heads.pointLabel q.origin (q.start,visitSource q) M₀

def seedReadout (large : ∀ x,d < p x) (q : heads.SourceLiveVisit)
    (M₀ : Relay.Label D (J (root₀ q))) : Prop :=
  let y : SeedBranch.Input heads joint (heads.seedFullShape joint q) := ⟨q,rfl⟩
  SeedBranch.Readout heads joint (heads.seedFullShape joint q)
    (Classical.choice (show Nonempty (SeedBranch.Input heads joint (heads.seedFullShape joint q)) from ⟨y⟩))
    large y M₀

end Holant.Oracle.Modular.TerminalProjectors
