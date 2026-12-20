import Holant.MachineTerminalChoiceLive
import Holant.MachineFibreTerminalQuery
import Holant.ResidueTerminalRouteGuard
import Holant.MachineTerminalJointAlignment
import Holant.MachineFibreLayoutGuard

/-! Select the occupied branch on the same production choice tape.
Dead choices can use the guarded empty fibre layout. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Oracle.Blocks Many.Restart Pauli
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,DecidableEq (J x)] [∀ x,Algebra (K x) (J x)]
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
local instance choiceAlg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)

local notation "Q" => Data.TerminalAlphabet.Queries heads.P bound
local notation "code" => Data.TerminalAlphabet.choiceCode (enc := enc) heads.P bound
local notation "root" => (fun q : Q => q.1)
local notation "up" => (fun v : Data.HeadRequest (S ∘ root) => (⟨v.1.1,v.2⟩ : Data.HeadRequest S))

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem choiceFrameAccess : Computes ((Data.wireIndex (S ∘ root)).inspect code)
    (fun v => (Data.wireIndex S).inspect enc (up v)) :=
  (Data.wireIndex S).call ((Builds.first _ _ : Computes code (fun q : Q => enc q.1)).read Sigma.fst (Data.wireIndex (S ∘ root)).origin)
    (Data.wireIndex (S ∘ root)).element

def choiceOccupied (q : Q) : Prop :=
  @Data.terminalChoiceLive Q D _ code (S ∘ root) (fun q => J q.1) (fun _ => inferInstance) (fun q => choiceAlg q.1)
    (l.pull root) d (fun v => heads.P (up v)) (joint.sectors.read up (heads.choiceFrameAccess bound)) (Data.TerminalAlphabet.chosen heads.P bound) q

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem choice_occupied_read (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests code (heads.choiceOccupied bound joint) := by
  let origin : Computes code (fun q : Q => enc q.1) := Builds.first _ _
  let data' := data.read root origin
  let extension' := extension.read root origin
  have choice := Data.TerminalAlphabet.chosen_row heads.P bound data ops heads.pRead
  exact @Data.InputData.read_terminal_choice_live Q D _ _ code (S ∘ root) (fun q => J q.1) (fun _ => inferInstance) (fun q => choiceAlg q.1)
    (l.pull root) d _ (fun v => heads.P (up v)) (joint.sectors.read up (heads.choiceFrameAccess bound))
    (Data.TerminalAlphabet.chosen heads.P bound) data' extension' choice m (fun q v => arity q.1 v)

omit [(x : X) → Fintype (J x)] [(x : X) → DecidableEq (J x)] in
theorem choice_guarded_layout_reads (data : Data.InputData enc S)
    (extension : Extension.Indexed enc (Data.order S) l)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (actual : ∀ q : {q : Q // heads.choiceOccupied bound joint q},PhysicalLayout (S q.val.1) d)
    (read : PhysicalLayout.Reads (fun q : {q : Q // heads.choiceOccupied bound joint q} => code q.val) actual) :
    PhysicalLayout.Reads code (PhysicalLayout.guarded («S» := S ∘ root) (heads.choiceOccupied bound joint) actual) := by
  let origin : Computes code (fun q : Q => enc q.1) := Builds.first _ _
  exact PhysicalLayout.reads_guarded («S» := S ∘ root) (heads.choiceOccupied bound joint) actual (data.read root origin)
    (heads.choice_occupied_read bound joint data extension ops arity) read

end Holant.Oracle.Modular.TerminalProjectors
