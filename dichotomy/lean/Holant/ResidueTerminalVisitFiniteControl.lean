import Holant.ResidueTerminalVisitShape

/-! Finite control records each port shape and the physical ordinals of
both selected slot incidences. The latter remain independent on loops. -/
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

abbrev ActiveLiveVisit := {q : heads.LiveVisit // heads.visitActive q.val}

local notation "activeSrc" => (fun q : heads.ActiveLiveVisit => code q.val.val)
local notation "req" => (fun q : heads.ActiveLiveVisit => q.val.val)
local notation "site" => (fun q : heads.ActiveLiveVisit => ((S (req q).origin).formalIncidence (req q).start).1)
local notation "portBook" => (fun q : heads.ActiveLiveVisit => (S (req q).origin).pos (site q))

def visitSourcePort (q : heads.ActiveLiveVisit) : (S (req q).origin).I (site q) :=
  (S (req q).origin).visitPort (req q).start

def visitTargetPort (q : heads.ActiveLiveVisit) : (S (req q).origin).I (site q) :=
  (S (req q).origin).visitExit (req q).start (req q).finish q.property.1.1.symm

def visitEndpointShape (q : heads.ActiveLiveVisit) : ℕ × ℕ × ℕ × ℕ :=
  (((portBook q).order (heads.visitSourcePort q)).val,
  ((portBook q).order (heads.visitTargetPort q)).val,
  ((S (req q).origin).formalSlot (req q).start).val,
  ((S (req q).origin).formalSlot (req q).finish).val)

def visitFullShape (q : heads.ActiveLiveVisit) : Oracle.Sizes × (ℕ × ℕ × ℕ × ℕ) :=
  (heads.visitShapeSignature joint q.val,heads.visitEndpointShape q)

omit [(x : X) → Fintype (J x)] in
theorem visit_endpoint_shape_read (data : Data.InputData enc S) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests activeSrc heads.visitEndpointShape := by
  let root : heads.ActiveLiveVisit → X := fun q => (req q).origin
  have origin : Computes activeSrc (fun q => enc (root q)) :=
    Data.TerminalAlphabet.visitRequest_origin.read req (.identity _)
  have start := Data.TerminalAlphabet.visitRequest_start (a := d) (b := d) (enc := enc) («S» := S) |>.read req (.identity activeSrc)
  have finish := Data.TerminalAlphabet.visitRequest_finish (a := d) (b := d) (enc := enc) («S» := S) |>.read req (.identity activeSrc)
  let flipped : ∀ q : heads.ActiveLiveVisit,Data.FormalEnd (S (root q)) d :=
    fun q => Data.formalFlip (req q).finish
  have flippedRead : Tape activeSrc (fun _ => Oracle.Tour.endCode) flipped :=
    finish.fst.of_pair (Tape.of_bool (finish.snd.bool.map Bool.not))
  let data' := data.read root origin
  have firstEnd := data'.formal_end start
  have secondEnd := data'.formal_end flippedRead
  have firstPort := Book.second firstEnd.1
  have secondPort : Read activeSrc portBook (heads.visitTargetPort) := by
    refine Builds.congr (Book.second secondEnd.1).build ?_
    intro q
    have move {v w : (S (root q)).W} (eq : v = w) (i : (S (root q)).I v) :
        ((S (root q)).pos w).name (eq ▸ i) = ((S (root q)).pos v).name i := by
      subst w
      rfl
    exact (move q.property.1.1.symm ((S (root q)).visitPort (flipped q))).symm
  have vertex := (visit_node data).read req (.identity _)
  have listed := data'.pos id site (.identity _) vertex
  have bound (q : heads.ActiveLiveVisit) : (portBook q).entries.length ≤ m :=
    (Book.length portBook q).le.trans (arity (root q) (site q))
  have srcPort := (Book.listed listed firstPort).limited (fun q => (Nat.le_of_lt
    ((portBook q).order (heads.visitSourcePort q)).isLt).trans (bound q))
  have dstPort := (Book.listed listed secondPort).limited (fun q => (Nat.le_of_lt
    ((portBook q).order (heads.visitTargetPort q)).isLt).trans (bound q))
  have srcSlot := firstEnd.2.limited (a := d) (fun q => Nat.le_of_lt
    ((S (root q)).formalSlot (req q).start).isLt)
  have dstSlot := (data'.formal_end finish).2.limited (a := d) (fun q => Nat.le_of_lt
    ((S (root q)).formalSlot (req q).finish).isLt)
  exact srcPort.map₂ (dstPort.map₂ (srcSlot.map₂ dstSlot Prod.mk) Prod.mk) Prod.mk

omit [(x : X) → Fintype (J x)] in
theorem visit_full_shape_read (data : Data.InputData enc S) {m : ℕ}
    (arity : ∀ x v,Fintype.card ((S x).I v) ≤ m) :
    Tests activeSrc (heads.visitFullShape joint) :=
  ((heads.visit_shape_signature_read joint data arity).read Subtype.val (.identity _)).map₂
    (heads.visit_endpoint_shape_read data arity) Prod.mk

end Holant.Oracle.Modular.TerminalProjectors
