import Holant.MachineSorted

/-! Moving between a tuple and its physical, line and auxiliary pieces. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X : Type} {σ : X → Type} {D : ∀ x, σ x → Type}
variable [∀ x t, Fintype (D x t)] [∀ x t, DecidableEq (D x t)]
variable {enc : X → Word} {U V W : ∀ x, Sorted (D x)} {d : ℕ}

namespace Catalogued
variable (g : Catalogued enc (fun x => (U x).schema) d)
variable (h : Catalogued enc (fun x => (V x).schema) d)
variable (j : Catalogued enc (fun x => (W x).schema) d)
variable {v : ∀ x, Tuple (D x) (U x).sort} {w : ∀ x, Tuple (D x) (V x).sort}
variable {z : ∀ x, Tuple (D x) (Sum.elim (U x).sort (V x).sort)}
include g h

theorem sortedLeft (hz : Tape enc (fun x => ((U x).sum (V x)).schema.row) z) :
    Tape enc (fun x => (U x).schema.row) (fun x => ClassicalSum.fst (D := D x) (s := (U x).sort) (t := (V x).sort) (z x)) := by
  apply g.row
  intro Y code r i hr hi
  have k := (g.sortedSum h).read r hr
  have m : Tape code (fun y => ((U (r y)).sum (V (r y))).schema.name)
      (fun y => Sum.inl (i y)) := hi.inl (fun y => (V (r y)).name)
  have t := k.cell (v := fun y => z (r y)) (hz.read r hr) m
  exact t

theorem sortedRight (hz : Tape enc (fun x => ((U x).sum (V x)).schema.row) z) :
    Tape enc (fun x => (V x).schema.row) (fun x => ClassicalSum.snd (D := D x) (s := (U x).sort) (t := (V x).sort) (z x)) := by
  apply h.row
  intro Y code r i hr hi
  have k := (g.sortedSum h).read r hr
  have m : Tape code (fun y => ((U (r y)).sum (V (r y))).schema.name)
      (fun y => Sum.inr (i y)) := hi.inr (fun y => (U (r y)).name)
  have t := k.cell (v := fun y => z (r y)) (hz.read r hr) m
  exact t

theorem sortedPair (hv : Tape enc (fun x => (U x).schema.row) v)
    (hw : Tape enc (fun x => (V x).schema.row) w) :
    Tape enc (fun x => ((U x).sum (V x)).schema.row) (fun x => ClassicalSum.pair (v x) (w x)) := by
  apply (g.sortedSum h).row
  intro Y code r i hr hi
  change Tape code (fun y => Tape.sumCode (U (r y)).name (V (r y)).name) i at hi
  apply hi.splitSum
  · intro Z src q t hq ht he
    have k := hr.read q hq
    apply ((g.read (r ∘ q) k).cell (hv.read _ k) ht).cast
    intro a
    rw [he]
    rfl
  · intro Z src q t hq ht he
    have k := hr.read q hq
    apply ((h.read (r ∘ q) k).cell (hw.read _ k) ht).cast
    intro a
    rw [he]
    rfl

include j

theorem layout : Catalogued enc (fun x => ((U x).sum ((V x).sum (W x))).schema) d :=
  g.sortedSum (h.sortedSum j)

omit h j in
theorem blocks (V W : ∀ x, Sorted (D x)) :
    Tape enc (fun x => Tape.array ((U x).sum ((V x).sum (W x))).name)
      (fun x => Layout.blocks (J := (V x).I) (H := (W x).I) (U x).L.indices) := by
  apply g.ordered.map
  exact fun _ _ _ hi => hi.inl _

omit g j in
theorem wires (U W : ∀ x, Sorted (D x)) :
    Tape enc (fun x => Tape.array ((U x).sum ((V x).sum (W x))).name)
      (fun x => Layout.wires (I := (U x).I) (H := (W x).I) (V x).L.indices) := by
  apply h.ordered.map
  intro Y code r i _ hi
  exact (hi.inl (fun y => (W (r y)).name)).inr _

theorem extras :
    Tape enc (fun x => ((U x).sum ((V x).sum (W x))).schema.subset)
      (fun x => Layout.extras (I := (U x).I) (J := (V x).I) (W x).L.indices) := by
  have z : Tape enc (fun x => Tape.array ((U x).sum ((V x).sum (W x))).name)
      (fun x => (W x).L.indices.map (Sum.inr ∘ Sum.inr)) := by
    apply j.indices.map
    intro Y code r i _ hi
    exact (hi.inr (fun y => (V (r y)).name)).inr _
  apply (g.layout h j).subset
  intro Y code r i hr hi
  apply ((z.read r hr).mem hi (fun _ => Sorted.unique _)).iff
  intro y
  exact List.mem_toFinset.symm

end Catalogued
end Holant.Oracle
