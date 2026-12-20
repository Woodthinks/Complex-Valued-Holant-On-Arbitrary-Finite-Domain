import Holant.MachineFibreSeedBond
import Holant.MachineFibreSeedSlot
import Holant.MachineFibreSeedProjector
import Holant.MachineFibreLineAction

/-! Read a line of a free source by the product detector in its own directed slot chart. -/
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

namespace SeedBranch
open VisitBranch (Axis Letter Config slotShape)
variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ)) (first : Input heads joint t)
local notation "Y" => (Input heads joint t)
local notation "q" => (fun y : Y => y.val.val.val)
local notation "root" => (fun y : Y => (q y).origin)
local notation "source" => (fun y : Y => code (q y))
local notation "axis" => (sourceAxis heads joint t first)
local notation "shape₀" => (slotShape (D := D) t (axis).1)
local notation "slot₀" => (axis).2
local notation "head" => (fun y : Y => (⟨root y,(S (root y)).formalWire (q y).start⟩ : Data.HeadRequest S))


attribute [local instance] VisitBranch.letterNonempty
local instance seedReadAlgebra (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local notation "idx" => (Sites.Selection.matrixAlphabet D)

def Readout (large : ∀ x,d < p x) (y : Y) (M₀ : Relay.Label D (J (root y))) : Prop :=
  let slot := sourceSlot heads joint t first large y
  Seed.Readout (nativeKet heads joint t y) axis (free heads joint t y) slot.U slot.V
    ((lineSide (q y).start.2 M₀).submatrix idx idx)

omit [(x : X) → Fintype (J x)] in
theorem nativeKet_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l) (a : Config (D := D) t) :
    (l.pull root).Item false (fun _ => True) source (fun y => nativeKet heads joint t y a) := by
  have origin : Computes source (fun y => enc (root y)) :=
    Data.TerminalAlphabet.visitRequest_origin.read q (.identity _)
  let up := fun w : Data.HeadRequest (S ∘ root) => (⟨root w.1,w.2⟩ : Data.HeadRequest S)
  have nodeRead := (visit_node data).read q (show Computes source source from .identity _)
  have labels := (Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data).read q
    (show Computes source source from .identity _)
  exact @Data.InputData.read_terminal_port_sector Y D _ _ source
    (fun y => S (root y)) (fun y => J (root y)) (fun _ => inferInstance) (fun _ => inferInstance)
    (l.pull root) d _ (fun w => heads.P (up w)) (joint.sectors.read up (frameAccess heads joint t))
    (fun y => ((S (root y)).formalIncidence (q y).start).1) (fun y => (q y).labels)
    (fun y => letters heads joint t y a) (data.read root origin) (extension.read root origin)
    nodeRead labels (letters_read heads joint t data a)

omit [(x : X) → Fintype (J x)] in
theorem readout_test (large : ∀ x,d < p x) (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    {Z : Type} {src₀ : Z → Word} (r : Z → Y)
    (M₀ : ∀ z,Relay.Label D (J (root (r z)))) (hr : Computes src₀ (fun z => source (r z)))
    (hM : MatRead src₀ (l.pull (root ∘ r)) M₀) :
    Tests src₀ (fun z => Readout heads joint t first large (r z) (M₀ z)) := by
  have origin : Computes source (fun y => enc (root y)) :=
    Data.TerminalAlphabet.visitRequest_origin.read q (.identity _)
  have side := (Data.TerminalAlphabet.visitRequest_start («S» := S) (a := d) (b := d) (enc := enc)).read
    (q ∘ r) hr
  have slot := sourceSlot_read heads joint t first large data extension.field
  have M₁ := lineSide_read side.snd.bool hM
  exact Seed.readout_test ((extension.field.read root origin).read r hr)
    (fun a => (nativeKet_read heads joint t data extension a).read _ hr) axis
    (fun i => (free_read heads joint t i data extension).read _ hr)
    (slot.1.read r hr) (slot.2.read r hr)
    (M := fun z => (lineSide (q (r z)).start.2 (M₀ z)).submatrix idx idx)
    (fun a b => M₁ (idx a) (idx b))

end SeedBranch
end Holant.Oracle.Modular.TerminalProjectors
