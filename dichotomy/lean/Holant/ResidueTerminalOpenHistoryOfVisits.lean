import Holant.ResidueTerminalVisitCompiled
import Holant.ResidueTerminalVisitNumbered
import Holant.ClassicalRouteOpenHistoryFromSteps
import Holant.MachineRouteCycleOpenData
import Holant.ResidueTerminalVisitAnyPositions
import Holant.ResidueTerminalRoutePeerNames
import Holant.ClassicalRouteStream
import Holant.ClassicalRouteActualHistory
import Holant.ResidueTerminalVisitExit
import Holant.ResidueTerminalPointEncoding
import Holant.MachineRouteFormalWireRead

/-! Active independently labelled visits decode both formal ends to
actual physical local slots, including distinct loop incidences. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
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


omit [(x : X) → Fintype (J x)] in
/-- A present initial anchor selects a real physical formal end. -/
theorem routeAnchor_present_formal (x : X) (s : End ((S x).formalSize d)) (j : Fin d)
    (live : heads.P ⟨x,(S x).formalWire s⟩ j ≠ 0)
    (key : Key d (Fintype.card (D × D)) (J x))
    (present : Data.routeAnchor heads.routeTable (Pauli.Sites.Selection.matrixAlphabet D) x s j = some key) :
    ∃ formal : (model x).model.scan.Selection.Formal,
      routeFormalEnd (model := model) x formal = s := by
  have nonzero : heads.pointProjector x (s,j) ≠ 0 := by
    intro zero
    unfold pointProjector at zero
    dsimp only at zero
    simp [Data.routeAnchor,zero] at present
  obtain ⟨u,eq⟩ := heads.encodePoint_onto_present x (s,j) ⟨live,nonzero⟩
  exact ⟨Pauli.Sites.Selection.formalAt u,congrArg Prod.fst eq⟩

omit [(x : X) → Fintype (J x)] in
/-- The nonempty numerical steps of a short path assemble into one
physical history with every endpoint exactly aligned. -/
theorem open_physical_history_of_occupied_steps
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot)
    (x : X) (path : Oracle.Tour.Path ((S x).formalSize d)) (last : Fin (path.steps+1))
    (first : (model x).model.scan.Selection.Formal)
    (firstCode : routeFormalEnd (model := model) x first = path.position 0)
    (occupied : ∀ k : Fin last.val, ∃ labels :
      (S x).I (((S x).formalIncidence (path.position ⟨k.val,by omega⟩)).1) → Fin d,
      heads.visitOccupied (heads.visitCompressedLive joint)
        ⟨x,path.position ⟨k.val,by omega⟩,path.position ⟨k.val+1,by omega⟩,labels⟩) :
    ∃ history : Pauli.Sites.Selection.OpenNumberedHistory (model x).model.scan.Selection
        (fun _ => rfl) last.val,
      ∀ i,routeFormalEnd (model := model) x (history.site i) = path.position ⟨i.val,by omega⟩ := by
  let position : Fin (last.val+1) → End ((S x).formalSize d) :=
    fun i => path.position ⟨i.val,by omega⟩
  apply Pauli.Sites.Selection.openNumberedHistory_of_steps
    (routeFormalEnd (model := model) x) (routeFormalEnd_injective (model := model) x)
    position first firstCode
  intro k
  obtain ⟨labels,active,live⟩ := occupied k
  obtain ⟨s,t,visit,source,target⟩ := heads.visit_present_numbered joint
    ⟨x,path.position ⟨k.val,by omega⟩,path.position ⟨k.val+1,by omega⟩,labels⟩ active live
  exact ⟨s,t,visit,source,target⟩

omit [(x : X) → Fintype (J x)] in
/-- Present compiled keys supply the physical start and every physical
step required by the short-history construction. -/
theorem open_physical_history_of_present_keys
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot)
    (pure : Q → Prop)
    (selected : ∀ q : heads.VisitPure (heads.visitCompressedLive joint) pure,
      Key d (Fintype.card (D × D)) (J q.val.origin))
    (x : X) (path : Oracle.Tour.Path ((S x).formalSize d)) (last : Fin (path.steps+1))
    (j : Fin d) (live : heads.P ⟨x,(S x).formalWire (path.position 0)⟩ j ≠ 0)
    (anchor : ∃ key,Data.routeAnchor heads.routeTable (Pauli.Sites.Selection.matrixAlphabet D)
      x (path.position 0) j = some key)
    (steps : ∀ k : Fin last.val, ∃ labels :
      (S x).I (((S x).formalIncidence (path.position ⟨k.val,by omega⟩)).1) → Fin d,
      ∃ key,heads.visitCompiled (heads.visitCompressedLive joint) pure selected
        ⟨x,path.position ⟨k.val,by omega⟩,path.position ⟨k.val+1,by omega⟩,labels⟩ = some key) :
    ∃ history : Pauli.Sites.Selection.OpenNumberedHistory (model x).model.scan.Selection
        (fun _ => rfl) last.val,
      ∀ i,routeFormalEnd (model := model) x (history.site i) = path.position ⟨i.val,by omega⟩ := by
  obtain ⟨key,anchor⟩ := anchor
  obtain ⟨first,firstCode⟩ := heads.routeAnchor_present_formal x (path.position 0) j live key anchor
  apply heads.open_physical_history_of_occupied_steps joint x path last first firstCode
  intro k
  obtain ⟨labels,key,present⟩ := steps k
  refine ⟨labels,?_⟩
  by_contra absent
  have h := heads.visit_compiled_absent (heads.visitCompressedLive joint) pure selected
    ⟨x,path.position ⟨k.val,by omega⟩,path.position ⟨k.val+1,by omega⟩,labels⟩ absent
  rw [present] at h
  cases h

omit [(x : X) → Fintype (J x)] in
/-- When every cyclic menu has a present key, the physical history
includes the return visit and therefore also covers the final prefix. -/
theorem closed_physical_history_of_occupied_steps
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot)
    (x : X) (path : Oracle.Tour.Path ((S x).formalSize d))
    (first : (model x).model.scan.Selection.Formal)
    (firstCode : routeFormalEnd (model := model) x first = path.position 0)
    (occupied : ∀ k : Fin (path.steps+1), ∃ labels :
      (S x).I (((S x).formalIncidence (path.position k)).1) → Fin d,
      heads.visitOccupied (heads.visitCompressedLive joint)
        ⟨x,path.position k,path.position (finRotate _ k),labels⟩) :
    ∃ history : Pauli.Sites.Selection.NumberedHistory (model x).model.scan.Selection
        (fun _ => rfl) path.steps,
      (∀ i : Fin (path.steps+1),routeFormalEnd (model := model) x (history.site i.castSucc) = path.position i) ∧
      routeFormalEnd (model := model) x (history.site (Fin.last (path.steps+1))) = path.position 0 := by
  let position : Fin (path.steps+2) → End ((S x).formalSize d) := fun i =>
    if h : i.val < path.steps+1 then path.position ⟨i.val,h⟩ else path.position 0
  have source (k : Fin (path.steps+1)) : position k.castSucc = path.position k := by
    exact dite_eq_left k.isLt
  have target (k : Fin (path.steps+1)) : position k.succ = path.position (finRotate _ k) := by
    by_cases h : k.val < path.steps
    · simp [position,h,finRotate_of_lt h]
    · have eq : k = Fin.last path.steps := Fin.ext (by rw [Fin.val_last]; omega)
      subst k
      simp [position]
  have steps : ∀ k : Fin (path.steps+1),
      ∃ s t : (model x).model.scan.Selection.Formal,
        Nonempty (Pauli.Sites.Selection.NumberedVisit (model x).model.scan.Selection
          (fun _ => rfl) s t) ∧
        routeFormalEnd (model := model) x s = position k.castSucc ∧
        routeFormalEnd (model := model) x t = position k.succ := by
    intro k
    obtain ⟨labels,active,live⟩ := occupied k
    obtain ⟨s,t,visit,hs,ht⟩ := heads.visit_present_numbered joint
      ⟨x,path.position k,path.position (finRotate _ k),labels⟩ active live
    exact ⟨s,t,visit,hs.trans (source k).symm,ht.trans (target k).symm⟩
  obtain ⟨history,aligned⟩ := Pauli.Sites.Selection.openNumberedHistory_of_steps
    (routeFormalEnd (model := model) x) (routeFormalEnd_injective (model := model) x)
    position first (by simpa [position] using firstCode) steps
  refine ⟨history.toNumberedHistory,?_,?_⟩
  · intro k
    exact (aligned k.castSucc).trans (source k)
  · have h := aligned (Fin.last (path.steps+1))
    simp [position] at h
    exact h

omit [(x : X) → Fintype (J x)] in
/-- The same physical cycle serves the open schedule with an appended
anchor and agrees with its wrapped endpoint position at every index. -/
theorem cycleOpen_physical_history_of_occupied_steps
    (joint : JointFrame.Aligned d ((Data.wireIndex S).inspect enc) (l.pull Sigma.fst)
      heads.P heads.guardedSlot)
    (x : X) (path : Oracle.Tour.Path ((S x).formalSize d))
    (first : (model x).model.scan.Selection.Formal)
    (firstCode : routeFormalEnd (model := model) x first = path.position 0)
    (occupied : ∀ k : Fin (path.steps+1), ∃ labels :
      (S x).I (((S x).formalIncidence (path.position k)).1) → Fin d,
      heads.visitOccupied (heads.visitCompressedLive joint)
        ⟨x,path.position k,path.position (finRotate _ k),labels⟩) :
    ∃ history : Pauli.Sites.Selection.OpenNumberedHistory (model x).model.scan.Selection
        (fun _ => rfl) (path.steps+1),
      ∀ i,routeFormalEnd (model := model) x (history.site i) =
        Oracle.Transfer.Local.cyclePosition path i := by
  obtain ⟨history,real,last⟩ := heads.closed_physical_history_of_occupied_steps
    joint x path first firstCode occupied
  refine ⟨history.toOpenNumberedHistory,?_⟩
  intro i
  by_cases h : i.val < path.steps+1
  · let k : Fin (path.steps+1) := ⟨i.val,h⟩
    have eq : i = k.castSucc := Fin.ext rfl
    rw [eq,Oracle.Transfer.Local.cyclePosition_cast]
    exact real k
  · have eq : i = Fin.last (path.steps+1) := Fin.ext (by rw [Fin.val_last]; omega)
    subst i
    rw [Oracle.Transfer.Local.cyclePosition_last]
    exact last

end Holant.Oracle.Modular.TerminalProjectors
