import Holant.ResidueTerminalCycleOpenArithmetic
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

def cycleMenuSource (i : Fin (path.steps+2)) : End ((S x).formalSize d) :=
  Oracle.Transfer.Local.cyclePosition path i

def cycleMenuTarget (i : Fin (path.steps+2)) : End ((S x).formalSize d) :=
  if h : i.val < path.steps+1 then path.position (finRotate _ ⟨i.val,h⟩) else path.position 0

abbrev CycleMenuLabel (i : Fin (path.steps+2)) :=
  Fin d ⊕ ((S x).I (((S x).formalIncidence (cycleMenuSource x path i)).1) → Fin d)

def cycleMenuLabels (i : Fin (path.steps+2)) : List (CycleMenuLabel x path i) :=
  if i.val < path.steps+1 then
    ((Data.TerminalAlphabet.visitBook x (cycleMenuSource x path i)).entries.map Sum.inr)
  else
    ((Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (cycleMenuSource x path i)⟩).map Sum.inl)

def cycleKeyAt (s t : End ((S x).formalSize d)) (a : Fin d ⊕ ((S x).I ((S x).formalIncidence s).1 → Fin d)) :
    Option (Key d (Fintype.card (D × D)) (J x)) :=
  match a with
  | .inl j => Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x s j
  | .inr labels => heads.visitCompiled (heads.visitCompressedLive joint) pure selected ⟨x,s,t,labels⟩

def cycleMenuKey (i : Fin (path.steps+2)) (a : CycleMenuLabel x path i) :
    Option (Key d (Fintype.card (D × D)) (J x)) :=
  heads.cycleKeyAt joint pure selected x (cycleMenuSource x path i) (cycleMenuTarget x path i) a

omit [(x : X) → Fintype (J x)] in
theorem cycleOpenData_menu_initial : ((site).cycleOpenData path).initial =
    (Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (path.position 0)⟩).filterMap
      (Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x (path.position 0)) := rfl

omit [(x : X) → Fintype (J x)] in
theorem cycleOpenData_menu_options (i : Fin (path.steps+2)) :
    ((site).cycleOpenData path).options i =
      (cycleMenuLabels heads x path i).filterMap (cycleMenuKey heads joint pure selected x path i) := by
  by_cases h : i.val < path.steps+1
  · rw [cycleMenuLabels,ite_eq_left h,List.filterMap_map]
    simp only [Oracle.Transfer.Local.cycleOpenData,routeSite,Data.TerminalAlphabet.independentRouteTable,
      dite_eq_left h]
    unfold cycleMenuKey CycleMenuLabel cycleMenuSource cycleMenuTarget Oracle.Transfer.Local.cyclePosition
    rw [dite_eq_left h, dite_eq_left h]
    rfl
  · rw [cycleMenuLabels,ite_eq_right h,List.filterMap_map]
    simp only [Oracle.Transfer.Local.cycleOpenData,routeSite,Data.TerminalAlphabet.independentRouteTable,
      dite_eq_right h]
    unfold cycleMenuKey CycleMenuLabel cycleMenuSource cycleMenuTarget Oracle.Transfer.Local.cyclePosition
    rw [dite_eq_right h, dite_eq_right h]
    rfl

end Holant.Oracle.Modular.TerminalProjectors
