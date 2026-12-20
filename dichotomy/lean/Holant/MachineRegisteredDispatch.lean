import Holant.MachineRegisteredTraceBridge

/-! Dispatch uses the exact key on the actual request. No choice of a
second witness, or transport of a native matrix between shapes, is needed. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 450000
noncomputable section

namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel Channel.Filtration Channel.Filtration.Physical
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.JointFrame Oracle.Chart.Weyl Oracle.Tour Oracle.Book
  Descent Many.Restart Pauli Pauli.Sites.Selection Change
open scoped Classical

variable {X D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Model F} {G : X → Instance F} {enc : X → Word}
  {K Ω J : X → Type} [∀ x,Field (K x)] [∀ x,Fintype (K x)]
  [∀ x,Field (Ω x)] [∀ x,Algebra (K x) (Ω x)]
  [∀ x,Field (J x)] [∀ x,Algebra (K x) (J x)]
  {p : X → ℕ} [∀ x,CharP (Ω x) (p x)] [∀ x,CharP (J x) (p x)]
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D
local notation "code" => Data.TerminalAlphabet.visitRequestCode («S» := S) (a := d) (b := d) enc

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M) (L := UniformNormalMenus.bookPalette D b M N)
    (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst) heads.P heads.guardedSlot)

namespace VisitBranch
attribute [local instance] VisitBranch.letterNonempty
open Oracle.Transfer UniformNormalMenus

variable [∀ x,Algebra (J x) (Ω x)]
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

local instance dispatchGround (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint
local notation "Q" => heads.VisitPure live₀ pure₀
local notation "request₀" => (fun q : Q => code q.val)
local notation "e₁" => (l.pull (fun q : Q => q.val.origin))
local notation "shape₀" => heads.pureFullShape joint pure₀

variable (fixed : ∀ t,FixedKeys heads joint large t)

private def inputIn (q : {q : Q // shape₀ q = t}) : PureInput heads joint t :=
  ⟨⟨heads.pureActiveLive joint pure₀ q.val,q.property⟩,⟨q.val.property.1.2,q.val.property.2⟩⟩

private abbrev outputIn (q : {q : Q // shape₀ q = t}) :=
  (fixed t).choose (inputIn heads joint t q)

private theorem output_read :
    Keys (fun q : {q : Q // shape₀ q = t} => code q.val.val)
      ((e₁).pull Subtype.val) (outputIn heads joint large t fixed) :=
  ((fixed t).choose_spec.1).read (inputIn heads joint t) (.identity _)

private abbrev selectedKey (q : Q) :=
  (fixed (shape₀ q)).choose (chosenInput heads joint q)

private abbrev selectedCert (q : Q) :=
  (fixed (shape₀ q)).choose_spec.2 (chosenInput heads joint q)

private theorem selected_read (data : Data.InputData enc S) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Keys request₀ e₁ (selectedKey heads joint large fixed) :=
  keys_on_diagonal (e := e₁) (heads.pure_full_shape_read joint pure₀ data arity)
    (fun t => outputIn heads joint large t fixed) (fun t => output_read heads joint large t fixed)

private abbrev selectedTape (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :=
  heads.visit_compiled_read live₀ pure₀ (selectedKey heads joint large fixed) data ops
    (heads.visit_compressed_live_read joint data extension arity)
    (heads.visit_numerical_bond_read joint data ops extension arity)
    (selected_read heads joint large fixed data arity)

private theorem selected_trace (q : Q) :
    PureTraceAt heads joint large q (selectedKey heads joint large fixed q) :=
  recorded_at heads joint large fixed q

theorem dispatch_keys (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m)
    (branches : ∀ t,FixedKeys heads joint large t) :
    CompiledKeys heads joint large := by
  refine ⟨selectedKey heads joint large branches,selected_read heads joint large branches data arity,
    selectedTape heads joint large branches data ops extension arity,fun q => ?_⟩
  have cert := selectedCert heads joint large branches q
  exact ⟨cert.1,cert.2.1,cert.2.2.1,cert.2.2.2.1,selected_trace heads joint large branches q⟩

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
