import Holant.MachineRouteCode

/-!
# The actual alphabets at every prefix

The sort of a coordinate records the size of its own alphabet. Thus
a label is always a name of a key. An empty alphabet is detected
before entering the scalar sweep.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
open Encoding ClassicalSum Transitions

abbrev Alphabet (w : ℕ) : Fin (w+1) → Type := fun i => Fin i.val

namespace Batch
variable {X : Type} {w : ℕ} (B : Batch X)

def width (w : ℕ) := ∀ j i, (B.trial j).size i ≤ w
def inhabited := ∀ j i, 0 < (B.trial j).size i

def cells (h : B.width w) : Sorted (Alphabet w) where
  I := B.Slot
  finite := inferInstance
  eq := inferInstance
  sort s := ⟨(B.trial s.1).size s.2,Nat.lt_succ_of_le (h _ _)⟩
  L := {
    indices := B.slots
    complete := B.all_slots
    values s := List.finRange _
    full := fun _ _ => by simp }
  name := B.slotCode
  unique := B.slot_unique
  letter _ := Tape.number
  distinct _ := Tape.number_unique

def getTokens (h : B.width w) (v : Row (B.cells h).schema.D) : B.Tokens :=
  fun j i => v ⟨j,i⟩

def saveTokens (h : B.width w) (z : B.Tokens) : Row (B.cells h).schema.D :=
  fun s => z s.1 s.2

def emptyRow (h : B.width w) (e : B.inhabited) : Row (B.cells h).schema.D :=
  fun s => ⟨0,e s.1 s.2⟩

theorem early {v : X} (h : ∀ j, (B.trial j).accepts v) : B.inhabited := by
  intro j i
  obtain ⟨z,_⟩ := h j
  exact Nat.zero_lt_of_lt (z i).isLt

theorem narrow (h : B.width w) : (B.cells h).schema.width w := by
  intro s
  constructor
  · change (List.finRange ((B.trial s.1).size s.2)).length ≤ w
    rw [List.length_finRange]
    exact h _ _
  · intro z
    simp only [cells,Sorted.schema,Tape.number,unary,List.length_replicate]
    exact z.isLt.le.trans (h s.1 s.2)

end Batch

namespace Readable
variable {U : Type} {enc : U → Word} {X : U → Type} {x : ∀ u, X u → Word}
variable {B : ∀ u, Batch (X u)} {w : ℕ} (h : Readable enc x B w)
include h

theorem catalog : Catalogued enc (fun u => ((B u).cells (h.width u)).schema) w where
  narrow u := (B u).narrow (h.width u)
  indices := h.slots
  values r _ hr hi := Tape.range ((h.read r hr).size hi)

theorem defaultRow (e : ∀ u, (B u).inhabited) :
    Tape enc (fun u => ((B u).cells (h.width u)).schema.row)
      (fun u => (B u).emptyRow (h.width u) (e u)) := by
  apply h.catalog.row
  intro Y code r i _ _
  exact Builds.const _ []

theorem available : Tests enc (fun u => (B u).inhabited) := by
  have t := h.slots.forall_mem (f := fun u s => 0 < ((B u).trial s.1).size s.2)
    (fun r _ hr hi => (Unary.const _ 0).lt ((h.read r hr).size hi))
  exact t.iff (fun u => ⟨fun v j i => v ⟨j,i⟩ ((B u).all_slots _),
    fun v s _ => v s.1 s.2⟩)

end Readable
end Holant.Oracle.Routing
