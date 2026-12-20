import Holant.MachineFibreChoiceValue
import Holant.MachineFibreRoutePanel
import Holant.ResidueTerminalVisitCompiled
import Holant.ResidueTerminalVisitNumericalBond

/-! Route the compiled pure transitions over the physical head
alphabet. Both the presentation and the block reader use this panel. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Oracle.Chart Oracle.Tour Oracle.Transfer Many.Restart Pauli
open Oracle.Chart.Transfer Oracle.Routing Channel.Filtration.Data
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
local instance choicePanelAlgebra (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))
local notation "d" => Fintype.card D

variable {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc)
    (l.pull Sigma.fst) heads.P heads.guardedSlot)
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (width : max 1 (Fintype.card D * (Fintype.card D)^2) ≤ w)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Oracle.Transfer.Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (guide : ∀ x,Guide (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)) (Fintype.card D))

def choiceSite (x : X) :=
  heads.routeSite bound (fun y s t a => heads.visitCompiled (heads.visitCompressedLive joint)
    (heads.visitNumericalBond joint) selected ⟨y,s,t,a⟩) x

variable (limited : ∀ x,(heads.choiceSite bound joint selected x).Limited (guide x) w)

def choicePanel : X → Panel w :=
  TerminalLineAlphabet.packetPanel (l := d^2) heads.P heads.pointCount bound width
    (heads.choiceSite bound joint selected) guide
    (numberedRegroup (Pauli.Sites.Selection.matrixAlphabet D)) limited

local notation "visCode" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc
variable {m : ℕ}

omit [(x : X) → Fintype (J x)] in
theorem choicePanel_presented (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l)
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (countRead : ∀ {Z : Type} {src : Z → Word} (t : Z → X) (pos : ∀ z,(S (t z)).C × Fin d),
      Computes src (fun z => enc (t z)) →
      Book.Read src (fun z => TerminalLineAlphabet.registerBook («S» := S) (a := d) (t z)) pos →
      ∀ i,Counts src (fun z => heads.pointCount (t z) (pos z).1 (pos z).2 i))
    (selectedRead : Keys (fun q : heads.VisitPure (heads.visitCompressedLive joint)
      (heads.visitNumericalBond joint) => visCode q.val) (l.pull (fun q => q.val.origin)) selected)
    (guided : Guided enc guide) :
    Presented enc (heads.choicePanel bound joint width selected guide limited) m :=
  heads.routeSite_presented_compiled (heads.visitCompressedLive joint)
    (heads.visitNumericalBond joint) selected bound data ops arity
    (heads.visit_compressed_live_read joint data extension arity)
    (heads.visit_numerical_bond_read joint data ops extension arity) selectedRead
    (TerminalLineAlphabet.catalog (l := d^2) heads.P heads.pointCount data ops heads.pRead countRead width)
    guided limited

end Holant.Oracle.Modular.TerminalProjectors
