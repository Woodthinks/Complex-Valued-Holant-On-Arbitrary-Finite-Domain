import Holant.ResidueTerminalChoiceLayout
import Holant.ResidueTerminalPhysicalRequestLive

/-! The choice layout and propagation readers use the actual local
tensor of the same normal book as the terminal scan. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
  Oracle.Transfer Oracle.Tour Oracle.Book Many.Restart Pauli Pauli.Sites.Selection
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Fintype (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N : FiniteForm.Menu} {E : Set ℂ}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "Q" => Data.TerminalAlphabet.VisitRequest S d d
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N E) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  (book : ∀ x,UniformNormalMenus.NormalBook (model x).model)

local instance bookLayoutAlg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))

def bookInput (_heads : TerminalProjectors (l := l) model scan θ) (book : ∀ x,UniformNormalMenus.NormalBook (model x).model) (x : X) := (model x).model.scan.r.updated (model x).model.scan.adjusted (book x).original

omit [(x : X) → Fintype (J x)] in
theorem bookInput_flat (x : X) : (model x).model.scan.Selection.Flat (heads.bookInput book x) :=
  (model x).model.scan.flat (book x).original

omit [(x : X) → Fintype (J x)] in
theorem choiceJointLayout_reads_book
    (choice : ∀ x,(S x).C → Fin d) (live : ∀ x w,heads.P ⟨x,w⟩ (choice x w) ≠ 0)
    (large : ∀ x,d < p x)
    (occupied : ∀ x v,(model x).model.scan.Selection.ketAt (heads.bookInput book x) v
      (heads.choiceLocalRow x (choice x) (live x) v) ≠ 0)
    (data : Data.InputData enc S) (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (bond : Q → Prop) (bondRead : Tests code bond)
    (choiceRead : Read enc (fun x => functions (S x).wires (fun _ => Book.fixed (Fin d))) choice)
    (bondMatch : ∀ x (u : (model x).model.scan.Selection.Point)
      (a : (model x).model.scan.Selection.LabelsAt u.1.1) (c : ℂ)
      (ready : Change.Ready (c • (model x).model.scan.Selection.ketAt (heads.bookInput book x) u.1.1 a))
      (j : (model x).model.scan.Selection.Positions u.1.1),
      bond (heads.physicalVisitRequest x u a j) ↔ ready.Bond ⟨u.1.2,u.2.2⟩ j) :
    BondLayout.Reads enc (heads.choiceJointLayout joint choice live large (heads.bookInput book)
      (heads.bookInput_flat book) occupied) := by
  exact heads.choiceJointLayout_reads_actual joint choice live large (heads.bookInput book)
    (heads.bookInput_flat book) occupied data ops extension arity bond bondRead choiceRead
    (heads.physicalVisitRequest_live_iff joint book) bondMatch

end Holant.Oracle.Modular.TerminalProjectors
