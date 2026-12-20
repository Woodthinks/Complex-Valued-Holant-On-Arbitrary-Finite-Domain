import Holant.ResidueTerminalVisitQuery
import Holant.MachineTerminalJointAlignment

/-! Test the complete compressed input table directly. Its coordinates
are padded to the fixed alphabet, so this test covers all joint shapes. -/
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
local notation "root" => (fun q : Q => q.origin)
local notation "site" => (fun q : Q => ((S q.origin).formalIncidence q.start).1)
local notation "up" => (fun w : Data.HeadRequest (S ∘ root) => (⟨w.1.origin,w.2⟩ : Data.HeadRequest S))

local instance (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

omit [(x : X) → Fintype (J x)] in
theorem visitAllPortAccess (_heads : TerminalProjectors (l := l) model scan θ) : Computes ((Data.wireIndex (S ∘ root)).inspect code)
    (fun w => (Data.wireIndex S).inspect enc (up w)) :=
  (Data.wireIndex S).call (Data.TerminalAlphabet.visitRequest_origin.read Sigma.fst (Data.wireIndex (S ∘ root)).origin)
    (Data.wireIndex (S ∘ root)).element

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)

def visitCompressedEntry (q : Q) (word : (S q.origin).I (site q) → Fin d) : J q.origin :=
  let F' := joint.sectors.read up heads.visitAllPortAccess
  ∑ t : (S q.origin).I (site q) → D,
    (∏ i,if dual (S q.origin).pin (site q) i then
      F'.paddedU ⟨q,edge (S q.origin).pin (site q) i⟩ (q.labels i) (t i) (word i)
    else F'.paddedV ⟨q,edge (S q.origin).pin (site q) i⟩ (q.labels i) (word i) (t i)) *
      algebraMap (S q.origin).K (J q.origin) ((S q.origin).table (site q) t)

def visitCompressedLive (q : Q) : Prop :=
  ∃ word : (S q.origin).I (site q) → Fin d,heads.visitCompressedEntry joint q word ≠ 0

omit [(x : X) → Fintype (J x)] in
theorem visit_compressed_live_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests code (heads.visitCompressedLive joint) := by
  let F' := joint.sectors.read up heads.visitAllPortAccess
  let data' := data.read root Data.TerminalAlphabet.visitRequest_origin
  let extension' := extension.read root Data.TerminalAlphabet.visitRequest_origin
  have node := visit_node data
  have ports := data'.pos id site (.identity _) node
  have labels := Data.TerminalAlphabet.visitRequest_fixed_labels (a := d) (b := d) data
  have words : Listable code (fun q => functions ((S q.origin).pos (site q))
      (fun _ => Book.fixed (Fin d))) := by
    apply Book.list_functions ports
      (fun q => (Book.length (fun q => (S q.origin).pos (site q)) q).le.trans (arity q.origin (site q)))
    intro Y source r i hr hi
    exact Book.list_fixed (Fin d) source
  apply Book.any words
  intro Y source r word hr hw
  let up' := fun w : Data.HeadRequest ((S ∘ root) ∘ r) => (⟨r w.1,w.2⟩ : Data.HeadRequest (S ∘ root))
  have access' : Computes ((Data.wireIndex ((S ∘ root) ∘ r)).inspect source)
      (fun w => (Data.wireIndex (S ∘ root)).inspect code (up' w)) :=
    (Data.wireIndex (S ∘ root)).call (hr.read Sigma.fst (Data.wireIndex ((S ∘ root) ∘ r)).origin)
      (Data.wireIndex ((S ∘ root) ∘ r)).element
  have read := @Data.InputData.read_terminal_port_sector Y D _ _ source
    (fun y => S (r y).origin) (fun y => J (r y).origin) (fun _ => inferInstance)
    (fun _ => inferInstance) ((l.pull root).pull r) d _
    (fun w => heads.P (up (up' w))) (F'.read up' access')
    (fun y => site (r y)) (fun y => (r y).labels) word (data'.read r hr) (extension'.read r hr)
    (node.read r hr) (labels.read r hr) hw
  exact (read.eq (extension'.field.read r hr).zero).not

end Holant.Oracle.Modular.TerminalProjectors
