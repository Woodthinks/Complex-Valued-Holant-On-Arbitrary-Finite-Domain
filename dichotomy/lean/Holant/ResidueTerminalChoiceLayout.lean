import Holant.ResidueTerminalPhysicalDegree
import Holant.ResidueTerminalChoiceMate
import Holant.ResidueTerminalChoiceHitRead
import Holant.ResidueTerminalSeedMatch

/-! Build the physical fibre layout from the actual joint slot degrees,
the current occupied choice and its propagated registration set. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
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
local notation "W" => (fun x => (model x).model.scan.Selection)
local instance layoutAlg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (choice : ∀ x,((terminalData T G ρ e i₀ z) x).C → Fin (Fintype.card D))
  (live : ∀ x w,heads.P ⟨x,w⟩ (choice x w) ≠ 0)
  (large : ∀ x,(Fintype.card D) < p x)

include large in
omit [(x : X) → Fintype (J x)] in
theorem choicePoint_present_of_degree (x : X) (s : Data.FormalEnd (S x) d)
    (positive : 0 < Data.formalJointDegree joint choice live x s.1) :
    heads.pointPresent x (heads.choicePoint x (choice x) s) := by
  have actual := (heads.formalJointDegree_actual joint choice live large x s.1).mp positive
  change ∃ k : (terminalHead model ⟨x,(S x).formalWire s⟩).U.L.I,
    slotNumber (model := model) ⟨x,(S x).formalWire s⟩ k = (S x).formalSlot s at actual
  obtain ⟨k,slot⟩ := actual
  let j : Cut.Used (heads.P ⟨x,(S x).formalWire s⟩) :=
    ⟨choice x ((S x).formalWire s),live x ((S x).formalWire s)⟩
  have anchor := heads.routeAnchor_live x s j (Pauli.Sites.Selection.matrixAlphabet D) k slot
  constructor
  · exact j.property
  · intro zero
    simp only [pointProjector,choicePoint] at zero
    simp [Data.routeAnchor] at anchor
    exact anchor zero

variable (f : ∀ x v,Change.Config (Pauli.Local (ports (G x)) (fun _ => D) v) → ℂ)
  (hf : ∀ x,((fun x => (model x).model.scan.Selection) x).Flat (f x))
  (occupied : ∀ x v,((fun x => (model x).model.scan.Selection) x).ketAt (f x) v (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)

def choiceJointLayout (x : X) : BondLayout (S x) d :=
  heads.choiceBondLayout x (choice x) (f x) (hf x) (Data.formalJointDegree joint choice live x)
    (fun _ _ edge => heads.choiceEdge_degree_positive joint choice live large x (f x) edge)
    (heads.choiceEdge_mate_of_occupied x (choice x) (f x) (Data.formalJointDegree joint choice live x)
      (hf x) (live x) (occupied x) (heads.choicePoint_present_of_degree joint choice live large x))

omit [(x : X) → Fintype (J x)] in
theorem choiceJointLayout_reads (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (liveVisit bond : Q → Prop) (liveRead : Tests code liveVisit) (bondRead : Tests code bond)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice)
    (start : ∀ x u,heads.pointFreeSeed liveVisit bond x (heads.encodePoint x u) ↔ (W x).starts (f x) u)
    (locBond : ∀ x u v,heads.pointLocalBond liveVisit bond x (heads.encodePoint x u) (heads.encodePoint x v) ↔
      (W x).localBond (f x) u v) :
    BondLayout.Reads enc (heads.choiceJointLayout joint choice live large f hf occupied) := by
  apply heads.choiceBondLayout_reads liveVisit bond data ops arity liveRead bondRead choice choiceRead f hf
    (Data.formalJointDegree joint choice live)
    (fun x _ _ edge => heads.choiceEdge_degree_positive joint choice live large x (f x) edge)
    (fun x => heads.choiceEdge_mate_of_occupied x (choice x) (f x) (Data.formalJointDegree joint choice live x)
      (hf x) (live x) (occupied x) (heads.choicePoint_present_of_degree joint choice live large x))
  · intro Y source r i hr hi
    exact data.read_formalJointDegree joint choice live choiceRead r i hr hi
  · exact start
  · exact locBond

omit [(x : X) → Fintype (J x)] in
/-- Once the common-place live and bond tests have been identified,
the executable registration layout follows for the actual choice. -/
theorem choiceJointLayout_reads_actual (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (bond : Q → Prop) (bondRead : Tests code bond)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice)
    (liveMatch : ∀ x (u : (W x).Point) (a : (W x).LabelsAt u.1.1) (j : (W x).Positions u.1.1),
      heads.visitCompressedLive joint (heads.physicalVisitRequest x u a j) ↔ (W x).ketAt (f x) u.1.1 a ≠ 0)
    (bondMatch : ∀ x (u : (W x).Point) (a : (W x).LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (W x).ketAt (f x) u.1.1 a)) (j : (W x).Positions u.1.1),
      bond (heads.physicalVisitRequest x u a j) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ j) :
    BondLayout.Reads enc (heads.choiceJointLayout joint choice live large f hf occupied) := by
  have locBond (x : X) (u v : (W x).Point) :=
    heads.pointLocalBond_iff_physical_compressed x joint bond (f x) (hf x) (liveMatch x) (bondMatch x) u v
  have start (x : X) (u : (W x).Point) :=
    heads.pointFreeSeed_iff_physical x joint bond (f x) (hf x) (liveMatch x) (bondMatch x) (locBond x) u
  exact heads.choiceJointLayout_reads joint choice live large f hf occupied data ops arity
    (heads.visitCompressedLive joint) bond (heads.visit_compressed_live_read joint data extension arity)
    bondRead choiceRead start locBond

end Holant.Oracle.Modular.TerminalProjectors
