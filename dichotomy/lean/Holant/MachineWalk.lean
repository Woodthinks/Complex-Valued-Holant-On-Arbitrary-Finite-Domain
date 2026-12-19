import Holant.MachineMatrix
import Holant.MachineWeights
import Holant.ClassicalWalk

/-!
# Unregistered cycles with variable dimensions

Every matrix product uses one table of intermediate entries, of size
polynomial in the carrier and field sizes. The product over cycles
reads only one indexed walk at a time.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding ClassicalSum.Cycle
variable {X : Type} {enc : X → Word} {K : X → Type} {e : Index K}
variable {n : X → ℕ} [∀ x, Field (K x)]

theorem Index.RingOps.matrixList {l : ∀ x, List (Matrix (Fin (n x)) (Fin (n x)) (K x))}
    (b : e.RingOps false (fun _ => True) enc) (hn : Counts enc n)
    (h : Tape enc (fun x => Tape.array (Tape.matrixCode (e.scalar x))) l) :
    Tape enc (fun x => Tape.matrixCode (e.scalar x)) (fun x => (l x).prod) := by
  refine h.prefixes (fun _ w => w.prod) (b.matrixUnit hn) ?_
    (hn.size.array (hn.size.array b.clock.size)) ?_
  · intro Y code r v t hr hv _ ht
    have j := hn.read r hr
    exact ((b.read r hr).matrixMul j j j ht hv).cong (fun _ => by simp)
  · exact fun x _ _ => Tape.matrix_bound _ _ (e.scalar_size x)

structure WalkProgram (enc : X → Word) {K : X → Type} (e : Index K)
    (w : ∀ x, Walk (K x)) : Prop where
  dimension : Counts enc (fun x => (w x).dim)
  length : Counts enc (fun x => (w x).steps + 1)
  entry : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin ((w (r y)).steps + 1))
    (a z : ∀ y, Fin (w (r y)).dim), Computes code (fun y => enc (r y)) →
    Counts code (fun y => (i y).val) → Counts code (fun y => (a y).val) →
    Counts code (fun y => (z y).val) →
    (e.pull r).Item false (fun _ => True) code
      (fun y => (w (r y)).matrices (i y) (a y) (z y))

theorem WalkProgram.value {w : ∀ x, Walk (K x)} (h : WalkProgram enc e w)
    (b : e.RingOps false (fun _ => True) enc) :
    e.Item false (fun _ => True) enc (fun x => (w x).value) := by
  unfold Walk.value
  apply b.matrixTrace h.dimension
  apply b.matrixList h.dimension
  apply Tape.ofFn h.length
  have s := h.dimension.atBase (fun x => (w x).steps+1)
  apply Tape.matrix s s
  intro Y code r a z hr ha hz
  exact (h.entry (fun y => (r y).1) (fun y => (r y).2) a z
    ((Builds.base _ _).read r hr) ((Unary.index _ _).read r hr) ha hz).tape

structure Walks (enc : X → Word) {K : X → Type} (e : Index K)
    (u : ∀ x, List (Walk (K x))) : Prop where
  count : Counts enc (fun x => (u x).length)
  get : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (u (r y)).length),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    WalkProgram code (e.pull r) (fun y => (u (r y)).get (i y))

theorem Walks.product {u : ∀ x, List (Walk (K x))} (h : Walks enc e u)
    (b : e.RingOps false (fun _ => True) enc) :
    e.Item false (fun _ => True) enc (fun x => Walk.product (u x)) := by
  have a := b.product (f := fun x i => ((u x).get i).value) h.count
    (fun r i hr hi => (h.get r i hr hi).value (b.read r hr))
  apply a.cong
  intro x
  rw [← Fin.prod_ofFn,Walk.product]
  simp

end Holant.Oracle
