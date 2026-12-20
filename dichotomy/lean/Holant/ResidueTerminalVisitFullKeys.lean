import Holant.ResidueTerminalVisitFiniteControl

/-! Reassemble pure keys across the full incidence-and-slot control. -/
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
local instance fullKeyAlg (x : X) : Algebra (S x).K (J x) := inferInstanceAs (Algebra (K x) (J x))
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩

variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
  heads.P heads.guardedSlot)


def pureActiveLive (pure : Q → Prop)
    (q : heads.VisitPure (heads.visitCompressedLive joint) pure) : heads.ActiveLiveVisit :=
  ⟨heads.pureVisitLive joint pure q,q.property.1.1⟩

def pureFullShape (pure : Q → Prop)
    (q : heads.VisitPure (heads.visitCompressedLive joint) pure) : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ) :=
  heads.visitFullShape joint (heads.pureActiveLive joint pure q)

omit [(x : X) → Fintype (J x)] in
theorem pure_full_shape_read (pure : Q → Prop) (data : Data.InputData enc S) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests (fun q : heads.VisitPure (heads.visitCompressedLive joint) pure => code q.val)
      (heads.pureFullShape joint pure) :=
  (heads.visit_full_shape_read joint data arity).read (heads.pureActiveLive joint pure) (.identity _)

omit [(x : X) → Fintype (J x)] in
theorem visit_compiled_from_full_shapes (data : Data.InputData enc S)
    (ops : l.RingOps false (fun _ => True) enc) (extension : Extension.Indexed enc (Data.order S) l)
    {m : ℕ} (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) (pure : Q → Prop) (pureRead : Tests code pure)
    (key : ∀ t,∀ q : {q : heads.VisitPure (heads.visitCompressedLive joint) pure //
      heads.pureFullShape joint pure q = t},Key d (Fintype.card (D × D)) (J q.val.val.origin))
    (read : ∀ t,Keys (fun q : {q : heads.VisitPure (heads.visitCompressedLive joint) pure //
      heads.pureFullShape joint pure q = t} => code q.val.val)
      (l.pull (fun q => q.val.val.origin)) (key t)) :
    ∃ selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
      Key d (Fintype.card (D × D)) (J q.val.origin),
      Tape code (fun q => Tape.opt (keyCode (l.scalar q.origin)))
        (heads.visitCompiled (heads.visitCompressedLive joint) pure selected) ∧
      ∀ t q,selected q.val = key t q :=
  heads.visit_compiled_from_shapes (heads.visitCompressedLive joint) pure data ops
    (heads.visit_compressed_live_read joint data extension arity) pureRead
    (heads.pureFullShape joint pure) (heads.pure_full_shape_read joint pure data arity) key read

end Holant.Oracle.Modular.TerminalProjectors
