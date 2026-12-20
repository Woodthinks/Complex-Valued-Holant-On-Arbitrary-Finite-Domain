import Holant.MachineRegisteredTrialOrth
import Holant.MachineRegisteredTrialHistory
import Holant.ResidueTerminalVisitStep
import Holant.ResidueTerminalAnchorStep
import Holant.MachineRouteCycleOpenData
import Holant.ClassicalRouteActualTerminal

/-! Every arithmetic letter acts between the source and target sectors
of its numbered physical visit. The return step uses the initial sector. -/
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

omit [(x : X) → Fintype (J x)] in
theorem visit_trial_live (q : Q) (key : Key d (Fintype.card (D × D)) (J q.origin))
    (present : heads.visitCompiled (heads.visitCompressedLive joint) pure selected q = some key) :
    heads.P ⟨q.origin,(S q.origin).formalWire q.start⟩ (visitSource q) ≠ 0 ∧
    heads.P ⟨q.origin,(S q.origin).formalWire q.finish⟩ (visitTarget q) ≠ 0 := by
  have active : heads.visitOccupied (heads.visitCompressedLive joint) q := by
    by_contra absent
    have h := heads.visit_compiled_absent (heads.visitCompressedLive joint) pure selected q absent
    rw [present] at h
    cases h
  have sectors := heads.visit_compressed_sectors_live joint q active.2
  refine ⟨?_,(heads.visit_exit_point_present q active.1 sectors).1⟩
  rw [← Data.visitPort_edge (S q.origin) q.start]
  exact sectors _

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

def trialArithmeticRows : history.ArithmeticRows ((site).data path) where
  sector formal j := heads.trialSector x (routeFormalEnd (model := model) x formal) j
  initial := by
    intro key member
    have m : key ∈ (Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (path.position 0)⟩).filterMap
        (Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x (path.position 0)) := member
    obtain ⟨j,hj,hkey⟩ := List.mem_filterMap.mp m
    have live := (Data.TerminalAlphabet.mem_labels heads.P _ j).mp hj
    obtain ⟨a,b,h⟩ := heads.routeAnchor_step joint large x (path.position 0) j live key hkey
    rw [a,b,aligned]
    have first : Oracle.Transfer.Local.cyclePosition path 0 = path.position 0 := by
      simp [Oracle.Transfer.Local.cyclePosition]
    rw [first,trialSector,ite_eq_left live]
    exact h
  entry := by
    intro k key member
    have m : key ∈ (Data.TerminalAlphabet.visitBook x (path.position k)).entries.filterMap
        (fun a => heads.visitCompiled (heads.visitCompressedLive joint) pure selected
          ⟨x,path.position k,path.position (finRotate _ k),a⟩) := member
    obtain ⟨a,_,hkey⟩ := List.mem_filterMap.mp m
    obtain ⟨left,right,h⟩ := heads.visit_compiled_step joint large pure selected selectedStep
      ⟨x,path.position k,path.position (finRotate _ k),a⟩ key hkey
    obtain ⟨liveA,liveB⟩ := heads.visit_trial_live joint pure selected
      ⟨x,path.position k,path.position (finRotate _ k),a⟩ key hkey
    rw [left,right,aligned,aligned,Oracle.Transfer.Local.cyclePosition_cast,
      Oracle.Transfer.Local.cyclePosition_succ,trialSector,trialSector,ite_eq_left liveA,ite_eq_left liveB]
    exact h
  orth := fun _ _ _ neq => heads.trialSector_orth x _ _ _ neq

end Holant.Oracle.Modular.TerminalProjectors
