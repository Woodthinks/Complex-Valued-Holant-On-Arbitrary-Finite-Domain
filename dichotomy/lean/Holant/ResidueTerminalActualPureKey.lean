import Holant.ResiduePhaseBranchData
import Holant.MachineRegisteredDispatch

/-! Compile the common-shape key across the input tape, retaining its witnesses. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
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
  (agree : ∀ x,(algebraMap (J x) (Ω x)) = (θ x).toRingHom)
  (book : ∀ x,NormalBook (model x).model)
  (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (t : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ))

local instance actualPureGround (x : X) : Algebra (S x).K (J x) :=
  inferInstanceAs (Algebra (K x) (J x))

include agree book large

/-- Empty branches have an empty input tape. At all occupied shapes the
physical construction produces the key together with its trace. -/
theorem actual_pure_key_all (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) :
    FixedKeys heads joint large t :=
  (fixed_keys_iff_nonempty heads joint large t).mpr fun h =>
    actual_pure_key heads joint agree book large t h data ops extension

theorem actual_visit_compiled_traced (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    CompiledKeys heads joint large :=
  dispatch_keys heads joint large data ops extension arity fun t =>
    actual_pure_key_all heads joint agree book large t data ops extension

/-- Every pure key is now compiled from the actual joint frames and
actual occupied physical row, on the original visit request tape. -/
theorem actual_visit_compiled (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    ∃ selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
      Key d (Fintype.card (D × D)) (J (q).val.origin),
      Tape code (fun q => Tape.opt (keyCode (l.scalar (q).origin)))
        (heads.visitCompiled (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) selected) := by
  exact (actual_visit_compiled_traced heads joint agree book large data ops extension arity).elim
    fun selected cert => ⟨selected,cert.2.1⟩

/-- The compiled pure key keeps the same endpoint names and its
numerical route step certificate for the physical passage model. -/
theorem actual_visit_compiled_certified (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc)
    (extension : Extension.Indexed enc (Data.order S) l) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    ∃ selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
      Key d (Fintype.card (D × D)) (J (q).val.origin),
      Tape code (fun q => Tape.opt (keyCode (l.scalar (q).origin)))
        (heads.visitCompiled (heads.visitCompressedLive joint) (heads.visitNumericalBond joint) selected) ∧
      ∀ q,(selected q).1 = visitSource (q).val ∧ (selected q).2.1 = visitTarget (q).val ∧
        Pauli.Route.StepAt
          (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
            (q).val.origin (q).val.start (visitSource (q).val))
          (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
            (q).val.origin (q).val.finish (visitTarget (q).val)) (selected q).2.2 ∧
        ∃ M N, selected q = (visitSource (q).val,visitTarget (q).val,
          ClassicalSum.Cycle.Transition.C M N) := by
  refine (actual_visit_compiled_traced heads joint agree book large data ops extension arity).elim
    fun selected cert => ⟨selected,cert.2.1,fun q => ?_⟩
  have h := cert.2.2 q
  exact ⟨h.1,h.2.1,h.2.2.1.elim fun M step => ⟨M,True,step⟩,h.2.2.2.1⟩

end VisitBranch
end Holant.Oracle.Modular.TerminalProjectors
