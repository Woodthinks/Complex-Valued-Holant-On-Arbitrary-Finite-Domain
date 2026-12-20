import Holant.ResidueTerminalVisitMenuCover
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
    routeFormalEnd (model := model) x (history.site i) = path.position ⟨i.val,(Nat.le_of_lt_succ i.isLt).trans_lt last.isLt⟩)

/-- Each real step enumerates actual port-label tables; the appended
step enumerates sector names at the terminal anchor. -/
def openSource (i : Fin (last.val+1)) : End ((S x).formalSize d) :=
  path.position ⟨i.val,(Nat.le_of_lt_succ i.isLt).trans_lt last.isLt⟩

def openTarget (i : Fin (last.val+1)) : End ((S x).formalSize d) :=
  if h : i.val < last.val then path.position ⟨i.val+1,(Nat.succ_le_of_lt h).trans_lt last.isLt⟩ else path.position last

abbrev OpenMenuLabel (i : Fin (last.val+1)) :=
  Fin d ⊕ ((S x).I (((S x).formalIncidence (openSource x path last i)).1) → Fin d)

def openMenuLabels (i : Fin (last.val+1)) : List (OpenMenuLabel x path last i) :=
  if i.val < last.val then
    ((Data.TerminalAlphabet.visitBook x (openSource x path last i)).entries.map Sum.inr)
  else
    ((Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (openSource x path last i)⟩).map Sum.inl)

def openMenuKey (i : Fin (last.val+1)) (a : OpenMenuLabel x path last i) :
    Option (Key d (Fintype.card (D × D)) (J x)) :=
  match a with
  | .inl j => Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D)
      x (openSource x path last i) j
  | .inr labels => heads.visitCompiled (heads.visitCompressedLive joint) pure selected
      ⟨x,openSource x path last i,openTarget x path last i,labels⟩

omit [(x : X) → Fintype (J x)] in
theorem openData_menu_initial : ((site).openData path last).initial =
    (Data.TerminalAlphabet.labels heads.P ⟨x,(S x).formalWire (path.position 0)⟩).filterMap
      (Data.routeAnchor heads.routeTable (Sites.Selection.matrixAlphabet D) x (path.position 0)) := by
  rfl

private theorem lift_menu {A B C : Type} (g : B → Option C)
    (e : A → B) (l : List A) (f : A → Option C) (agree : ∀ x, f x = g (e x)) :
    l.filterMap f = (l.map e).filterMap g := by
  rw [List.filterMap_map,show f = g ∘ e from funext agree]

omit [(x : X) → Fintype (J x)] in
theorem openData_menu_options (i : Fin (last.val+1)) :
    ((site).openData path last).options i =
      (openMenuLabels heads x path last i).filterMap (openMenuKey heads joint pure selected x path last i) := by
  by_cases h : i.val < last.val
  · simp [Oracle.Transfer.Local.openData,routeSite,Data.TerminalAlphabet.independentRouteTable,
      openMenuLabels,openMenuKey,openSource,openTarget,h]
    refine lift_menu (openMenuKey heads joint pure selected x path last i) Sum.inr _ _ ?_
    intro a
    have hh : openTarget x path last i = path.position ⟨i.val+1,(Nat.succ_le_of_lt h).trans_lt last.isLt⟩ :=
      dite_eq_left h
    let ev : End ((S x).formalSize d) → Option (Key d (Fintype.card (D × D)) (J x)) :=
      fun finish => heads.visitCompiled (heads.visitCompressedLive joint)
        pure selected ⟨x,openSource x path last i,finish,a⟩
    exact congrArg ev hh.symm
  · have eq : i = Fin.last last.val := Fin.ext (by rw [Fin.val_last];omega)
    subst i
    simp [Oracle.Transfer.Local.openData,routeSite,Data.TerminalAlphabet.independentRouteTable,
      openMenuLabels,openMenuKey,openSource,openTarget]
    exact lift_menu (openMenuKey heads joint pure selected x path last (Fin.last last.val))
      Sum.inl _ _ (fun _ => rfl)

end Holant.Oracle.Modular.TerminalProjectors
