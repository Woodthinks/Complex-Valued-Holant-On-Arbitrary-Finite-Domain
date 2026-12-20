import Holant.MachineRegisteredTrialVisit
import Holant.MachineRegisteredTrialPhysicalMenu

/-! Both independent trial menus and a single consistent global label assignment read the same numbered visit. -/
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 600000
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
  {ρ : ∀ x,AdjoinRoot T.poly →+* K x} {e : Index K} {i₀ : D} {l : Index J}
  {z : ∀ x,(start T (ρ x) (e.slot x) i₀ (G x)).State}
  {b : ℕ} {M N R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}

local notation "S" => (terminalData T G ρ e i₀ z)
local notation "d" => Fintype.card D

variable {model : ∀ x,EvaluationModel (G := G x) (K := K x) (Ω := Ω x) (b := b) (M := M)
    (L := UniformNormalMenus.bookPalette D b M N) (E := UniformNormalMenus.bookExclusions D b M N (UniformNormalMenus.coverExclusions D b M N R positive)) (z x).2}
  {scan : TerminalScan (ρ := ρ) (e := e) (i₀ := i₀) (enc := enc) model}
  {θ : ∀ x,J x →ₐ[K x] Ω x}
  (heads : TerminalProjectors (l := l) model scan θ)
  (joint : JointFrame.Aligned (Fintype.card D) ((Data.wireIndex (terminalData T G ρ e i₀ z)).inspect enc) (l.pull Sigma.fst)
    heads.P heads.guardedSlot)

  (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) (heads.visitNumericalBond joint),
    Key (Fintype.card D) (Fintype.card (D × D)) (J q.val.origin))
  (x : X)

omit [(x : X) → Fintype (J x)]

local notation "W₀" => (model x).model.scan.Selection

local notation "ν₀" => (model x).model.place
local notation "e₀" => Pauli.Sites.Selection.matrixAlphabet D

local notation "read₀" => (Pauli.Route.Comparison.ofSpinFrames e₀ (ν₀).A.subtype (ν₀).reduce
  (θ x).toRingHom Subtype.val_injective).reads
local notation "pure₀" => heads.visitNumericalBond joint
local notation "live₀" => heads.visitCompressedLive joint

open ClassicalSum.Cycle ClassicalSum.Cycle.Transition

local notation "H₀" => (model x).model.restart.valid
local notation "name₀" => heads.routeBlockNames x

variable {p : X → ℕ} [∀ x,CharP (J x) (p x)]
  (large : ∀ x,(Fintype.card D)^2 < p x)
  (datum : heads.TrialDatum joint x)

local notation "hF₀" => (datum.flat)
local notation "native₀" => (datum.frame)

local instance : NeZero d := ⟨Fintype.card_ne_zero⟩
local notation "tr₀" => (heads.visitCompiled live₀ pure₀ selected)

variable (selectedStep : ∀ q,(selected q).1 = visitSource q.val ∧ (selected q).2.1 = visitTarget q.val ∧
    Pauli.Route.StepAt
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.start (visitSource q.val))
      (Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
        q.val.origin q.val.finish (visitTarget q.val)) (selected q).2.2)
  (measured : heads.TrialMeasured joint selected x datum)

variable {a b' : (model x).model.scan.Selection.Formal}
  (visit : NumberedVisit ((model x).model.scan.Selection) (fun _ => rfl) a b')
  {s t : End (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D))}
  (hs : routeFormalEnd (model := model) x a = s)
  (ht : routeFormalEnd (model := model) x b' = t)

local notation "rel₀" => Transferred (read₀ (native₀ a) (native₀ b'))
local notation "row₀" => (visit.named name₀ H₀ hF₀)

include large measured selectedStep hs ht

theorem trial_visit_covers :
    (∀ labels ∈ (Data.TerminalAlphabet.visitBook x s).entries,∀ key,
      tr₀ ⟨x,s,t,labels⟩ = some key → ∃ u,Option.Rel rel₀ ((row₀).key u) (some key)) ∧
    (∀ u key,(row₀).key u = some key → ∃ labels ∈ (Data.TerminalAlphabet.visitBook x s).entries,
      Option.Rel rel₀ (some key) (tr₀ ⟨x,s,t,labels⟩)) := by
  rcases visit with ⟨v,i,j,different,source,target⟩
  subst a
  subst b'
  subst s
  subst t
  have atVertex : ((S x).formalIncidence (routeFormalEnd (model := model) x ⟨⟨v,i.1⟩,i.2⟩)).1 = v := by
    rw [routeFormalEnd_incidence]
  refine heads.trial_menu_rows joint selected x v _ _ atVertex _ _ ?_
  intro row
  rw [heads.trial_opposite_end x v j row]
  exact heads.trial_visit_read joint selected x large datum selectedStep measured v i j different row

theorem trial_visit_chosen {w : ℕ} (bound : d ≤ w) (q : heads.PointBlocks x) :
    Option.Rel rel₀ ((row₀).key (visit.localLabel name₀ H₀ hF₀ (heads.trialLabels x bound q)))
      (tr₀ ⟨x,s,t,Data.TerminalAlphabet.visitLabels heads.P bound x s q⟩) := by
  rcases visit with ⟨v,i,j,different,source,target⟩
  subst a
  subst b'
  subst s
  subst t
  have atVertex : ((S x).formalIncidence (routeFormalEnd (model := model) x ⟨⟨v,i.1⟩,i.2⟩)).1 = v := by
    rw [routeFormalEnd_incidence]
  let row : (W₀).LabelsAt v := fun i => heads.trialLabels x bound q ⟨v,i⟩
  rw [← heads.trial_visit_labels x bound _ v atVertex q,heads.trial_opposite_end x v j row]
  exact heads.trial_visit_read joint selected x large datum selectedStep measured v i j different row

end Holant.Oracle.Modular.TerminalProjectors
