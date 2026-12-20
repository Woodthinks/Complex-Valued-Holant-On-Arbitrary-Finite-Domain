import Holant.MachineRouteCycleOpenData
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
  (x : X) (path : Oracle.Tour.Path (((terminalData T G ρ e i₀ z) x).formalSize (Fintype.card D)))

local notation "site" => (heads.routeSite bound (fun x s t a =>
  heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,a⟩) x)
local notation "W" => (model x).model.scan.Selection

variable (history : Pauli.Sites.Selection.OpenNumberedHistory ((model x).model.scan.Selection) (fun _ => rfl) (path.steps+1))
  (aligned : ∀ i : Fin (path.steps+2),
    routeFormalEnd (model := model) x (history.site i) = Oracle.Transfer.Local.cyclePosition path i)

def cycleOpenArithmeticRows : history.ArithmeticRows ((site).cycleOpenData path) where
  sector formal j := Data.routeProjector heads.routeTable (Sites.Selection.matrixAlphabet D)
    x (routeFormalEnd (model := model) x formal) j
  initial := by
    intro key member
    have m : key ∈ (Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (path.position 0)⟩).filterMap
        (Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x (path.position 0)) := by
      simpa [Oracle.Transfer.Local.cycleOpenData,routeSite,Data.TerminalAlphabet.independentRouteTable] using member
    obtain ⟨j,hj,hkey⟩ := List.mem_filterMap.mp m
    have live := (Data.TerminalAlphabet.mem_labels heads.P _ j).mp hj
    obtain ⟨a,b,h⟩ := heads.routeAnchor_step joint large x (path.position 0) j live key hkey
    rw [a,b]
    simpa [Pauli.Sites.Selection.OpenNumberedHistory.completedSite,aligned,
      Oracle.Transfer.Local.cyclePosition] using h
  entry := by
    intro i key member
    by_cases real : i.val < path.steps+1
    · let k : Fin (path.steps+1) := ⟨i.val,real⟩
      have eqi : i = k.castSucc := Fin.ext rfl
      rw [eqi] at member ⊢
      have m : key ∈ (Data.TerminalAlphabet.visitBook x (path.position k)).entries.filterMap
          (fun a => heads.visitCompiled (heads.visitCompressedLive joint) pure selected
            ⟨x,path.position k,path.position (finRotate _ k),a⟩) := by
        simp only [Oracle.Transfer.Local.cycleOpenData,routeSite,Data.TerminalAlphabet.independentRouteTable,
          Fin.val_castSucc,dite_eq_left k.isLt] at member
        exact member
      obtain ⟨a,_,hkey⟩ := List.mem_filterMap.mp m
      obtain ⟨left,right,h⟩ := heads.visit_compiled_step joint large pure selected selectedStep
        ⟨x,path.position k,path.position (finRotate _ k),a⟩ key hkey
      rw [left,right]
      have up : k.castSucc.succ = k.succ.castSucc := rfl
      simp only [Pauli.Sites.Selection.OpenNumberedHistory.completedSite,up,Fin.snoc_castSucc,
        aligned,Oracle.Transfer.Local.cyclePosition_cast,Oracle.Transfer.Local.cyclePosition_succ]
      exact h
    · have eqi : i = Fin.last (path.steps+1) := Fin.ext (by rw [Fin.val_last]; omega)
      subst i
      have m : key ∈ (Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (path.position 0)⟩).filterMap
          (Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x (path.position 0)) := by
        simpa [Oracle.Transfer.Local.cycleOpenData,routeSite,Data.TerminalAlphabet.independentRouteTable] using member
      obtain ⟨j,hj,hkey⟩ := List.mem_filterMap.mp m
      have live := (Data.TerminalAlphabet.mem_labels heads.P _ j).mp hj
      obtain ⟨left,right,h⟩ := heads.routeAnchor_step joint large x (path.position 0) j live key hkey
      rw [left,right]
      simpa [Pauli.Sites.Selection.OpenNumberedHistory.completedSite,aligned,
        Oracle.Transfer.Local.cyclePosition_last] using h

end Holant.Oracle.Modular.TerminalProjectors
