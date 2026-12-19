import Holant.MachineRouteWatch
import Holant.MachineRouteTests
import Holant.MachineLayout

/-!
# The sorted alphabet of a routed instance

Each physical coordinate, line and prefix has its own sort. Two
prefixes of equal cardinality have independent tags. The catalog
of actual sectors can therefore interpret each separately.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
open Encoding Transitions ClassicalSum
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

structure Panel (w : ℕ) where
  inputs : Sorted (Alphabet w)
  lines : Sorted (Alphabet w)
  batch : Batch (Tuple (Alphabet w) inputs.sort)
  narrow : batch.width w
  scope : batch.Query → List inputs.I

namespace Panel
variable {w : ℕ} (P : Panel w)

abbrev Tag := P.inputs.I ⊕ P.lines.I ⊕ P.batch.Slot
def size (t : P.Tag) : Fin (w+1) :=
  Layout.sorts P.inputs.sort P.lines.sort (P.batch.cells P.narrow).sort t
abbrev D (t : P.Tag) := Fin (P.size t).val

def U : Sorted P.D where
  I := P.inputs.I
  finite := P.inputs.finite
  eq := P.inputs.eq
  sort := Sum.inl
  L := P.inputs.L
  name := P.inputs.name
  letter := P.inputs.letter
  unique := P.inputs.unique
  distinct := P.inputs.distinct

def V : Sorted P.D where
  I := P.lines.I
  finite := P.lines.finite
  eq := P.lines.eq
  sort j := .inr (.inl j)
  L := P.lines.L
  name := P.lines.name
  letter := P.lines.letter
  unique := P.lines.unique
  distinct := P.lines.distinct

def W : Sorted P.D where
  I := P.batch.Slot
  finite := inferInstance
  eq := inferInstance
  sort j := .inr (.inr j)
  L := (P.batch.cells P.narrow).L
  name := P.batch.slotCode
  letter _ := Tape.number
  unique := P.batch.slot_unique
  distinct _ := Tape.number_unique

abbrev S := P.U.triple P.V P.W
abbrev row := Layout.States P.D P.U.sort P.V.sort P.W.sort
abbrev choice := Tuple P.D P.U.sort
abbrev wire := Tuple P.D P.V.sort
abbrev extra := Tuple P.D P.W.sort
def aux (v : P.row) : P.batch.Tokens := fun j i => Layout.aux v ⟨j,i⟩
def physical (v : P.row) : P.choice := Layout.physical v

def neighborhood (q : P.batch.Query) : List P.S.I :=
  (P.scope q).map Sum.inl ++ (P.batch.watch q).map (Sum.inr ∘ Sum.inr)

def Local : Prop := ∀ q z, Constraint.Depends (D := P.U.schema.D) (P.scope q)
  (fun x => P.batch.check x z q)

def constraint (base : P.row) (q : P.batch.Query) : Constraint P.S.D :=
  P.batch.node P.S.L base P.neighborhood P.physical P.aux q

def jobs (base : P.row) : Fin P.batch.jobs.length → Constraint P.S.D :=
  P.batch.tasks P.S.L base P.neighborhood P.physical P.aux

theorem card (t : P.Tag) : Fintype.card (P.D t) ≤ w := by
  rw [Fintype.card_fin]
  exact Nat.le_of_lt_succ (P.size t).isLt

theorem small (m : ℕ) (h : ∀ q, (P.scope q).length ≤ m) (q : P.batch.Query) :
    (P.neighborhood q).length ≤ m+2 := by
  unfold neighborhood
  erw [List.length_append,List.length_map,List.length_map]
  exact Nat.add_le_add (h q) (P.batch.watch_length q)

theorem sound (base : P.row) (h : P.Local) (q : P.batch.Query) :
    (P.constraint base q).Sound := by
  apply Constraint.bounded_sound
  intro x y g
  have a := h q (P.aux x) (P.physical x) (P.physical y)
    (fun i hi => g (.inl i) (List.mem_append_left _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  exact a.trans (P.batch.watch_eq (P.physical y) q _ _
    (fun s hs => g (.inr (.inr s)) (List.mem_append_right _ (List.mem_map.mpr ⟨s,hs,rfl⟩))))

theorem project (base : P.row) (x : P.choice) (l : P.wire) :
    (∃ w : P.extra, ∀ i, (P.jobs base i).test (Layout.labels x l w) = true) ↔
      ∀ j, (P.batch.trial j).accepts x := by
  apply Iff.trans _ (P.batch.project x)
  constructor
  · rintro ⟨v,h⟩
    exact ⟨P.aux (Layout.labels x l v),
      (P.batch.tasks_iff P.S.L base P.neighborhood P.physical P.aux _).mp h⟩
  · rintro ⟨v,h⟩
    exact ⟨fun s => v s.1 s.2,
      (P.batch.tasks_iff P.S.L base P.neighborhood P.physical P.aux _).mpr h⟩

end Panel
end Holant.Oracle.Routing
