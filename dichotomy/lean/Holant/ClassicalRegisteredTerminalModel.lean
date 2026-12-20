import Holant.ClassicalRouteNamedTerminal

/-! A whole-row native model suffices at the end of every path.
The specialized coordinate frame is removed only at that endpoint. -/
set_option autoImplicit false
set_option maxHeartbeats 490000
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
  (path : NumberedHistory W he n) (name : BlockNames W (Fintype.card D))
  (H : Pauli.Physical S) (hf : W.Flat f)
  (enter : X → (path.namedStart name H).labels)
  (visit : ∀ i, X → (path.namedStep name H hf i).labels)
  {B : Oracle.Transfer.Visits Y (Fintype.card D) (Fintype.card (D × D)) K n}

local notation "A" => path.namedSchedule name H hf enter visit
local notation "e" => matrixAlphabet D

variable (P : SpinPassage S D L (path.namedSchedule name H hf enter visit) B) (ν : Descent.Place L) (ι : K →+* L)

local notation "Pass" => P.passage e ν.A.subtype ν.reduce ι Subtype.val_injective

def namedTerminalModelsOfNative (m : (Pass).Local) (ending : (Pass).Closed)
    (returns : path.site (Fin.last _) = path.site 0)
    (spin : P.SpinBlocks e ι)
    (specialize : ∀ (t : (W.item (path.site 0).1).J)
      {T : MapOn (D × D) ℂ} {R : MapOn (D × D) L},
      W.ActualRow f (pointAt (path.site 0) t) (pointAt (path.site 0) t) T →
      Along ν ((P.frame 0).1.matrixLift.reframe (P.frame 0).1.matrixLift T) R →
      Nonempty (ClosedNativeReturn R)) :
    P.TerminalModel H m := by
  refine SpinPassage.TerminalModel.ofSpinBlocks P H m ending spin ?_
  intro a equal
  let key := (A).schedule.key (Fin.last _) a
  have reach := m.forward.linked (m.reverse H) (Fin.last _) a
  have endpoints : key.1 = key.2.1 := reach.2.2.1.trans (equal.trans reach.2.2.2.1.symm)
  let row := path.named_closed_row name H hf enter visit returns reach.1 endpoints
  let t := row.choose
  have actualRow := row.choose_spec.2
  have h := P.linked_return H m ending.frame a
  have read := Comparison.along_ofSpinFrames h
  let T := (P.returnTransfer H m a).map ι
  let g := (P.frame 0).2
  have native : Nonempty (ClosedNativeReturn (g.matrixLift.reframe g.matrixLift T)) :=
    specialize t actualRow read
  let model := native.some.reframe g.inverseFrame
  have undo : g.inverseFrame.matrixLift.reframe g.inverseFrame.matrixLift
      (g.matrixLift.reframe g.matrixLift T) = T :=
    g.matrixLift.undo_reframe g.matrixLift T
  change ClosedNativeReturn T
  exact undo ▸ model

end Holant.Pauli.Sites.Selection.NumberedHistory
