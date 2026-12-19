import Holant.MachinePositions
import Holant.ClassicalBlocksValue

/-! Calling the physical-block algorithm. The two entry routines have
different domains: one receives a physical tuple, the other additionally
receives the line labels. No auxiliary assignment enters either routine. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum
attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

variable {X : Type} {σ : X → Type} {D : ∀ x, σ x → Type}
variable [∀ x t, Fintype (D x t)] [∀ x t, DecidableEq (D x t)]
variable {enc : X → Word} {U V W : ∀ x, Sorted (D x)} {d : ℕ}
variable {K : X → Type} {e : Index K} [∀ x, Field (K x)] [∀ x, DecidableEq (K x)]
variable [∀ x, Fintype (K x)] {n r : X → ℕ}

def Lines (enc : X → Word) (U V : ∀ x, Sorted (D x)) {K : X → Type} (e : Index K)
    (f : ∀ x, Tuple (D x) (U x).sort → Tuple (D x) (V x).sort → K x) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (a : Y → X)
    (v : ∀ y, Tuple (D (a y)) (U (a y)).sort) (w : ∀ y, Tuple (D (a y)) (V (a y)).sort),
    Computes code (fun y => enc (a y)) → Tape code (fun y => (U (a y)).schema.row) v →
    Tape code (fun y => (V (a y)).schema.row) w →
    (e.pull a).Item false (fun _ => True) code (fun y => f (a y) (v y) (w y))

abbrev Sorted.triple {σ : Type} {D : σ → Type} [∀ t, Fintype (D t)] [∀ t, DecidableEq (D t)] (U V W : Sorted D) := (U.sum (V.sum W)).schema

variable (a : Catalogued enc (fun x => (U x).schema) d)
variable (b : Catalogued enc (fun x => (V x).schema) d)
variable (c : Catalogued enc (fun x => (W x).schema) d)
variable (k : e.RingOps false (fun _ => True) enc)
variable {v : ∀ x, Layout.States (D x) (U x).sort (V x).sort (W x).sort}
variable {cs : ∀ x, Fin (n x) → Constraint ((U x).triple (V x) (W x)).D}
variable {bs : ∀ x, Fin (r x) → Constraint ((U x).triple (V x) (W x)).D}
variable (hv : Tape enc (fun x => ((U x).triple (V x) (W x)).row) v)
variable (hc : Constraints enc (fun x => (U x).triple (V x) (W x)) cs)
variable (hb : Constraints enc (fun x => (U x).triple (V x) (W x)) bs)
include a b c k hv hc hb

theorem Catalogued.evaluateLayout {f : ∀ x, Tuple (D x) (U x).sort → Tuple (D x) (V x).sort → K x}
    {g : ∀ x, Tuple (D x) (U x).sort → K x} (m : ℕ) (hf : Lines enc U V e f)
    (hg : Entries enc (fun x => (U x).schema) e g) :
    e.Item false (fun _ => True) enc
      (fun x => Layout.evaluate ((U x).triple (V x) (W x)).L m (v x) (cs x) (f x)
        (V x).L.indices (bs x) (W x).L.indices (g x) (U x).L.indices) := by
  let S := fun x => (U x).triple (V x) (W x)
  have t : Entries enc S e (fun x y =>
      f x (Layout.physical (D := D x) (s := (U x).sort) (t := (V x).sort) (u := (W x).sort) y)
        (Layout.lines (D := D x) (s := (U x).sort) (t := (V x).sort) (u := (W x).sort) y)) := by
    constructor
    intro Y code h u hr hu
    have j := a.read h hr
    have s := b.read h hr
    have r := c.read h hr
    exact hf h _ _ hr (j.sortedLeft (s.sortedSum r) hu)
      (s.sortedLeft r (j.sortedRight (s.sortedSum r) hu))
  have z : Entries enc S e (fun x y =>
      g x (Layout.physical (D := D x) (s := (U x).sort) (t := (V x).sort) (u := (W x).sort) y)) := by
    constructor
    intro Y code h u hr hu
    exact hg.call h _ hr ((a.read h hr).sortedLeft ((b.sortedSum c).read h hr) hu)
  exact t.withAux (a.layout b c) k m hv hc (b.wires U W) hb (a.extras b c) z (a.blocks V W)

theorem Catalogued.solveLayout {d' b' : ℕ}
    {F : ∀ x, Tuple (D x) (U x).sort → Option (Block (Tuple (D x) (V x).sort) (K x) d' b')}
    (m : ℕ) (hf : Lines enc U V e (fun x => Block.lines ∘ F x))
    (hg : Entries enc (fun x => (U x).schema) e (fun x => Block.compute ∘ F x)) :
    e.Item false (fun _ => True) enc
      (fun x => Layout.solve ((U x).triple (V x) (W x)).L m (v x) (cs x) (bs x)
        (F x) (V x).L.indices (W x).L.indices (U x).L.indices) :=
  a.evaluateLayout b c k hv hc hb m (f := fun x => Block.lines ∘ F x) @hf hg

end Holant.Oracle
