import Holant.MachineBlocks

/-! A single program services all physical block queries over the chosen
extension. Inactive queries return zero; the program builds charts only on
the subfamily of active queries. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle

open ClassicalSum Encoding
open scoped Classical

variable {X Y : Type} {K L : X → Type} [∀ x, Field (K x)]
  {enc : X → Word} {code : Y → Word} {e : Index K} {d b : ℕ}
  {c : ∀ x, L x → Word} {u : ∀ x, Block (L x) (K x) d b}

theorem BlockData.read (h : BlockData enc c e u) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    BlockData code (fun y => c (r y)) (e.pull r) (fun y => u (r y)) where
  reference := h.reference.read r hr
  cycles := ⟨h.cycles.count.read r hr, fun a i ha hi => h.cycles.get (r ∘ a) i (hr.read a ha) hi⟩
  frame := by
    obtain ⟨s, f⟩ := h.frame
    refine ⟨fun y => s (r y), ?_⟩
    exact {
      wires := f.wires.read r hr
      size := fun a i ha hi => f.size (r ∘ a) i (hr.read a ha) hi
      gates := f.gates.read r hr
      arity := fun a i ha hi => f.arity (r ∘ a) i (hr.read a ha) hi
      input := fun a i j ha hi hj => f.input (r ∘ a) i j (hr.read a ha) hi hj
      ket := fun a i ha hi => f.ket (r ∘ a) i (hr.read a ha) hi }
  lines := fun a l ha hl => h.lines (r ∘ a) l (hr.read a ha) hl

namespace Blocks

variable {σ : X → Type} {D : ∀ x, σ x → Type}
  [∀ x t, Fintype (D x t)] [∀ x t, DecidableEq (D x t)]
  (U V : ∀ x, Sorted (D x))

attribute [local instance] tupleSort Holant.ClassicalSum.Family.tupleEq

abbrev Query := Σ x, Tuple (D x) (U x).sort

def queryCode (enc : X → Word) (y : Query U) :=
  push (enc y.1) ((U y.1).schema.row y.2)

variable (P : Query U → Prop)

abbrev Active := {y : Query U // P y}

def activeCode (enc : X → Word) (a : Active U P) := queryCode U enc a.val

abbrev origin (a : Active U P) := a.val.1

def frame (B : ∀ a : Active U P,
    Block (Tuple (D (origin U P a)) (V (origin U P a)).sort) (K (origin U P a)) d b)
    (x : X) (v : Tuple (D x) (U x).sort) : Option (Block (Tuple (D x) (V x).sort) (K x) d b) :=
  if h : P ⟨x,v⟩ then some (B ⟨⟨x,v⟩,h⟩) else none

theorem ofActive (hp : Tests (queryCode U enc) P)
    {B : ∀ a : Active U P,
      Block (Tuple (D (origin U P a)) (V (origin U P a)).sort) (K (origin U P a)) d b}
    (h : BlockData (activeCode U P enc) (fun a => (V (origin U P a)).schema.row)
      (e.pull (origin U P)) B) :
    Blocks enc U V e (frame U V P B) := by
  refine ⟨?_,?_⟩
  · intro Z src r v hr hv
    apply (hp.read (fun z => ⟨r z,v z⟩) (hr.field hv)).iff
    intro z
    by_cases hz : P ⟨r z,v z⟩ <;> simp [frame,hz,Option.isSome]
  · intro Z src r v t hr hv ht
    have p (z : Z) : P ⟨r z,v z⟩ := by
      by_contra hn
      simpa [frame, hn] using ht z
    let a := fun z => (⟨⟨r z,v z⟩,p z⟩ : Active U P)
    have eq : (fun z => B (a z)) = t := by
      funext z
      change B ⟨⟨r z,v z⟩,p z⟩ = t z
      exact Option.some.inj (by simpa only [frame, dite_eq_left (p z)] using ht z)
    exact eq ▸ h.read a (hr.field hv)

def total (value : ∀ a : Active U P, K (origin U P a)) (x : X) : K x :=
  ∑ v : Tuple (D x) (U x).sort, if h : P ⟨x,v⟩ then value ⟨⟨x,v⟩,h⟩ else 0

omit [∀ x t, DecidableEq (D x t)] in
theorem sum_frame {B : ∀ a : Active U P,
    Block (Tuple (D (origin U P a)) (V (origin U P a)).sort) (K (origin U P a)) d b}
    {k : X → Type} [∀ x, Field (k x)] (φ : ∀ x, k x →+* K x)
    (value : ∀ a : Active U P, k (origin U P a))
    (h : ∀ a : Active U P, Block.contraction (some (B a)) = φ (origin U P a) (value a)) (x : X) :
    (∑ v, Block.contraction (frame U V P B x v)) = φ x (total U P value x) := by
  rw [total, map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : P ⟨x,v⟩
  · rw [frame, dite_eq_left hv, dite_eq_left hv]
    exact h ⟨⟨x,v⟩,hv⟩
  · rw [frame, dite_eq_right hv, dite_eq_right hv, map_zero]
    rfl

end Blocks
end Holant.Oracle
