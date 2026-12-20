import Holant.ResidueTerminalOpenMenus
import Holant.ResidueTerminalOpenArithmetic
import Holant.ResidueTerminalVisitStep
import Holant.ResidueTerminalAnchorStep
import Holant.MachineRouteOpenData
import Holant.ClassicalRouteOpenPassage

/-! The open numerical path has the actual guarded route projectors as
its arithmetic rows and every compiled visit supplies its model step. -/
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



variable {p : X → ℕ} [∀ x,CharP (J x) (p x)] (large : ∀ x,(Fintype.card D) ^ 2 < p x)
  {w : ℕ} (bound : (Fintype.card D) ≤ w)
  (pure : (Data.TerminalAlphabet.VisitRequest (terminalData T G ρ e i₀ z) (Fintype.card D) (Fintype.card D)) → Prop)
  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (selectedStep : ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    Pauli.Route.StepAt
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.start (visitSource q.val))
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2)
  (x : X) (path : Oracle.Tour.Path (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))) (last : Fin (path.steps+1))

local notation "site" => (heads.routeSite bound (fun x s t a =>
  heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,a⟩) x)
local notation "W" => (model x).model.scan.Selection

variable (history : Pauli.Sites.Selection.OpenNumberedHistory ((model x).model.scan.Selection) (fun _ => rfl) last.val)
  (aligned : ∀ i : Fin (last.val+1),
    routeFormalEnd (model := model) x (history.site i) = path.position ⟨i.val,by omega⟩)

variable (f : ∀ v,Change.Config (Pauli.Local (Holant.Oracle.Modular.ports (G x)) (fun _ => D) v) → ℂ)
  (H : Pauli.Physical (model x).model.restart.pool) (hf : ((model x).model.scan.Selection).Flat f)
  (frame : ((model x).model.scan.Selection).Formal → Pauli.Route.SpinFrame D (Ω x))

local notation "rows" => (heads.openArithmeticRows joint large bound pure selected selectedStep x path last history aligned)
local notation "P" => (history.spinPassage (heads.routeBlockNames x) H hf rows frame)
local notation "L₀" => ((P).passage (Sites.Selection.matrixAlphabet D)
  (model x).model.place.A.subtype (model x).model.place.reduce (θ x).toRingHom Subtype.val_injective)
local notation "startLabels" => (Data.TerminalAlphabet.labels heads.P
  ⟨x,(S x).formalWire (path.position 0)⟩)
local notation "startKey" => (Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x (path.position 0))

omit [(x : X) → Fintype (J x)] in
/-- The concrete terminal start and per-step books form the numerical
side of an open physical passage. The four comparisons apply only to
keys actually present in these books. -/
theorem openPassage_of_present_comparisons
    (startToPhysical : ∀ a ∈ startLabels,∀ key,startKey a = some key →
      ∃ b : (history.firstRows (heads.routeBlockNames x) H).labels,
        Option.Rel (L₀).initial ((history.firstRows (heads.routeBlockNames x) H).key b) (some key))
    (startToNumerical : ∀ a : (history.firstRows (heads.routeBlockNames x) H).labels,∀ key,
      (history.firstRows (heads.routeBlockNames x) H).key a = some key →
      ∃ b ∈ startLabels,Option.Rel (L₀).initial (some key) (startKey b))
    (visitToPhysical : ∀ i a,a ∈ openMenuLabels heads x path last i → ∀ key,
      openMenuKey heads joint pure selected x path last i a = some key →
      ∃ b : (history.stepRows (heads.routeBlockNames x) H hf i).labels,
        Option.Rel ((L₀).localRel i) ((history.stepRows (heads.routeBlockNames x) H hf i).key b) (some key))
    (visitToNumerical : ∀ i (a : (history.stepRows (heads.routeBlockNames x) H hf i).labels),∀ key,
      (history.stepRows (heads.routeBlockNames x) H hf i).key a = some key →
      ∃ b ∈ openMenuLabels heads x path last i,Option.Rel ((L₀).localRel i) (some key)
        (openMenuKey heads joint pure selected x path last i b)) : (L₀).Local := by
  apply history.local_from_present_visits (heads.routeBlockNames x) H hf rows frame
    (model x).model.place (θ x).toRingHom startLabels
    (openMenuLabels heads x path last) startKey (openMenuKey heads joint pure selected x path last)
  · exact heads.openData_menu_initial joint bound pure selected x path last
  · exact heads.openData_menu_options joint bound pure selected x path last
  · exact startToPhysical
  · exact startToNumerical
  · exact visitToPhysical
  · exact visitToNumerical

end Holant.Oracle.Modular.TerminalProjectors
