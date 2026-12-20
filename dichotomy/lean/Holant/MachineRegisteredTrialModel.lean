import Holant.ClassicalRegisteredTerminalModel
import Holant.ClassicalRegisteredVisits
import Holant.MachineRegisteredTrialNative
import Holant.MachineRegisteredTrialRows
import Holant.MachineRegisteredTrialSpin

/-! The native and mismatch branches of the returned transfer follow
from the same arithmetic rows and the same playback spin frame. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 650000
noncomputable section
namespace Holant.Oracle.Modular.TerminalProjectors
open Matrix Integral Channel.Filtration Channel.Filtration.Data Oracle.Chart Oracle.Chart.Transfer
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
local instance : NeZero d := ⟨Fintype.card_ne_zero⟩



variable (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)
  {w : ℕ} (bound : (Fintype.card D) ≤ w) (pure : Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

local notation "site" => (heads.routeSite bound (fun x s t a =>
  heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,a⟩) x)
local notation "W" => (model x).model.scan.Selection

variable {p : X → ℕ} [∀ x,CharP (J x) (p x)] (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  (selectedStep : ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    Pauli.Route.StepAt
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.start (visitSource q.val))
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2)
  (path : Oracle.Tour.Path (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)))
  (history : Pauli.Sites.Selection.NumberedHistory ((model x).model.scan.Selection) (fun _ => rfl) path.steps)
  (aligned : ∀ i : Fin (path.steps+2),
    routeFormalEnd (model := model) x (history.site i) = Oracle.Transfer.Local.cyclePosition path i)


variable {f : Pauli.LocalKet (ports (G x)) (fun _ => D)}
  (hf : (model x).model.scan.Selection.Flat f)
  (frame : (model x).model.scan.Selection.Formal → Pauli.Route.SpinFrame D (Ω x))

local notation "n₀" => (model x).model
local notation "ν" => (n₀).place
local notation "e₀" => Sites.Selection.matrixAlphabet D
local notation "name₀" => (heads.routeBlockNames x)
local notation "H₀" => (n₀).restart.valid
local notation "enter₀" => (history.startLabel name₀ H₀)
local notation "visit₀" => (history.stepLabel name₀ H₀ hf)
local notation "rows₀" => (heads.trialArithmeticRows joint bound pure selected x large selectedStep path history aligned)
local notation "spin₀" => (history.namedSpinPassage name₀ H₀ hf enter₀ visit₀ rows₀ frame)
local notation "pass₀" => ((spin₀).passage e₀ (ν).A.subtype (ν).reduce (θ x).toRingHom Subtype.val_injective)

variable [∀ x,CharP (Ω x) (p x)]

def trialTerminalModel
    (source : ∀ s,(frame s).1 = ((model x).playback.frame (model x).gauge s.1).complexSpin)
    (returns : history.site (Fin.last _) = history.site 0) (m : (pass₀).Local) :
    (spin₀).TerminalModel H₀ m := by
  let first := routeFormalEnd (model := model) x (history.site 0)
  let spins : (spin₀).SpinBlocks e₀ (θ x).toRingHom :=
    ⟨heads.trialSpin x first,fun i => (heads.trialSpin_support x first i).1,
      fun i => (heads.trialSpin_support x first i).2,heads.trialSpin_orth x first⟩
  have closed := history.namedSpinPassage_closed name₀ H₀ hf enter₀ visit₀ ν (θ x).toRingHom
    rows₀ frame returns
  refine history.namedTerminalModelsOfNative name₀ H₀ hf enter₀ visit₀ spin₀ ν
    (θ x).toRingHom m closed returns spins ?_
  intro t A B row read
  change Along (ν) ((frame (history.site 0)).1.matrixLift.reframe
    (frame (history.site 0)).1.matrixLift A) B at read
  rw [source] at read
  have small : d < p x := by nlinarith [large x]
  exact (model x).playback.actual_port_closed_native (model x).gauge small hf
    (Sites.Selection.pointAt (history.site 0) t) row read

end Holant.Oracle.Modular.TerminalProjectors
