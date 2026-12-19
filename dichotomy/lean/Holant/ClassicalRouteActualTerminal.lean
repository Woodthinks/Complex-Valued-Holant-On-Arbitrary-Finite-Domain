import Holant.ClassicalRouteActualHistory
import Holant.ClassicalRouteGaugedReturn
import Holant.MachineRouteSpinSupport

/-! A numerical terminal key is compared with a reachable key of the
actual physical schedule. A matching key has a native return model,
and unequal endpoints have zero regrouped trace. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection.NumberedHistory

open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer Oracle.Chart.Transfer
  ClassicalSum ClassicalSum.Family Route Display Slot.Toral
open scoped Classical

attribute [local instance] tupleSort Family.tupleEq Catalog.occupiedTuple

variable {α D V X Y K L : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V] [Field K] [DecidableEq K] [Field L]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection} {he : ∀ p,N.e p = Equiv.refl D} {n : ℕ}
  {f : ∀ v, Change.Config (Local I (fun _ => D) v) → ℂ}
  (path : NumberedHistory W he n) (H : Pauli.Physical S) (hf : W.Flat f)
  (enter : X → (path.anchor H).labels) (visit : ∀ i, X → (path.step H hf i).labels)
  {B : Oracle.Transfer.Visits Y (Fintype.card D) (Fintype.card (D × D)) K n}
  (P : SpinPassage S D L (path.schedule H hf enter visit) B)
  (ν : Descent.Place L) (ι : K →+* L)

local notation "A" => path.schedule H hf enter visit
local notation "e" => matrixAlphabet D
local notation "Pass" => P.passage e ν.A.subtype ν.reduce ι Subtype.val_injective

structure ArithmeticRows (B : Oracle.Transfer.Visits Y (Fintype.card D) (Fintype.card (D × D)) K n) where
  sector : W.Formal → Fin (Fintype.card D) → Matrix (MatrixIndex D) (MatrixIndex D) K
  initial : ∀ a ∈ B.initial, StepAt (sector (path.site 0) a.1) (sector (path.site 0) a.2.1) a.2.2
  entry : ∀ i a, a ∈ B.options i →
    StepAt (sector (path.site i.castSucc) a.1) (sector (path.site i.succ) a.2.1) a.2.2
  orth : ∀ s a b, a ≠ b → sector s a * sector s b = 0

def spinPassage (rows : path.ArithmeticRows B) (frame : W.Formal → SpinFrame D L) :
    SpinPassage S D L A B where
  cert := path.lists H hf enter visit
  model := ⟨rows.sector ∘ path.site,rows.initial,rows.entry⟩
  hermitian i := Route.padSectors_hermitian (W.edgeSectors_sectors (path.site 0))
    (W.blockNumbers (path.site 0).1) e i
  frame := frame ∘ path.site

omit [DecidableEq K] in
theorem spinPassage_closed (rows : path.ArithmeticRows B) (frame : W.Formal → SpinFrame D L)
    (returns : path.site (Fin.last _) = path.site 0) :
    ((path.spinPassage H hf enter visit rows frame).passage e ν.A.subtype ν.reduce ι Subtype.val_injective).Closed := by
  refine ⟨?_,?_,?_,rows.orth (path.site 0)⟩
  · change W.routePlacement (path.site (Fin.last _)) = W.routePlacement (path.site 0)
    rw [returns]
  · change frame (path.site (Fin.last _)) = frame (path.site 0)
    rw [returns]
  · change rows.sector (path.site (Fin.last _)) = rows.sector (path.site 0)
    rw [returns]

def terminalModels (m : (Pass).Local) (ending : (Pass).Closed)
    (returns : path.site (Fin.last _) = path.site 0)
    (spin : P.SpinBlocks e ι)
    (chart : ∀ t : (W.item (path.site 0).1).J, SlotFrameRead ν (P.frame 0).1 (pointAt (path.site 0) t))
    (localLift : ∀ {a b : W.Point} {M : Matrix (SpaceAt a) (SpaceAt b) ℂ}, W.Leap f a b M →
      ∃ c : ℂ, ∃ M' N', c ≠ 0 ∧ Along ν ((normFactor (c • M))⁻¹ • (c • M)) M' ∧ Along ν (c • M)ᴴ N') :
    P.TerminalModel H m := by
  refine SpinPassage.TerminalModel.ofSpinBlocks P H m ending spin ?_
  intro a equal
  let key := (A).schedule.key (Fin.last _) a
  have reach := m.forward.linked (m.reverse H) (Fin.last _) a
  have endpoints : key.1 = key.2.1 := reach.2.2.1.trans (equal.trans reach.2.2.2.1.symm)
  let row := path.closed_row H hf enter visit returns reach.1 endpoints
  let t := row.choose
  have actualRow := row.choose_spec.2
  have h := P.linked_return H m ending.frame a
  have read := Comparison.along_ofSpinFrames h
  let T := (P.returnTransfer H m a).map ι
  let g := (P.frame 0).2
  have native : Nonempty (ClosedNativeReturn (g.matrixLift.reframe g.matrixLift T)) :=
    actualRow.gauged_native hf (chart t) read localLift
  let model := native.some.reframe g.inverseFrame
  have undo : g.inverseFrame.matrixLift.reframe g.inverseFrame.matrixLift
      (g.matrixLift.reframe g.matrixLift T) = T :=
    g.matrixLift.undo_reframe g.matrixLift T
  change ClosedNativeReturn T
  exact undo ▸ model

section Certificates

variable [Fintype K]
  {σ J : Type} {D' : σ → Type} [∀ u,Fintype (D' u)] [Fintype J] [DecidableEq J]
  {s : J → σ} {catalog : Catalog S D'}
  (rows : path.ArithmeticRows B) (frame : W.Formal → SpinFrame D L)

local notation "Built" => path.spinPassage H hf enter visit rows frame
local notation "Compared" => SpinPassage.passage Built e ν.A.subtype ν.reduce ι Subtype.val_injective
local notation "wins" => terminalRegrouped (numberedRegroup e)

theorem certified_native (returns : path.site (Fin.last _) = path.site 0)
    (m : (Compared).Local) (spin : (Built).SpinBlocks e ι)
    (chart : ∀ t : (W.item (path.site 0).1).J, SlotFrameRead ν (frame (path.site 0)).1 (pointAt (path.site 0) t))
    (localLift : ∀ {a b : W.Point} {M : Matrix (SpaceAt a) (SpaceAt b) ℂ}, W.Leap f a b M →
      ∃ c : ℂ, ∃ M' N', c ≠ 0 ∧ Along ν ((normFactor (c • M))⁻¹ • (c • M)) M' ∧ Along ν (c • M)ᴴ N')
    (x : Tuple D' s → X) (y : Tuple D' s → Y)
    (z : Tuple D' s → (B.schedule.withTerminal wins).Tokens)
    (h : Route.Observes catalog s (path.physicalMenus H hf enter visit) x
      (fun i a => (m.labels H i).symm (z a i)))
    (hx : ∀ a, (A).schedule.available (x a)) (hy : ∀ a, B.schedule.available (y a))
    (hk : ∀ a, Option.Rel (Compared).initial ((A).enter (x a)) (B.enter (y a)))
    (ht : ∀ a i, Option.Rel ((Compared).localRel i) ((A).action i (x a)) (B.action i (y a))) :
    Checks (catalog.family H) (ν.A.subtype.comp (residueDomain ν.reduce ι).subtype) (residueRestrict ν.reduce ι) s
      (B.schedule.withTerminal wins) y z := by
  let ending := path.spinPassage_closed H hf enter visit ν ι rows frame returns
  let model := path.terminalModels H hf enter visit Built ν ι m ending returns spin chart localLift
  exact (Built).certified H m ending path.fit_start model y z h hx hy hk ht

end Certificates

end Holant.Pauli.Sites.Selection.NumberedHistory
