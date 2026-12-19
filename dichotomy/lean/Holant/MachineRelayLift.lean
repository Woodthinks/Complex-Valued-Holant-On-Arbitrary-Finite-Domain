import Holant.MachineFuseSearch
import Holant.MachineSubindex
import Holant.MachineTuples

/-!
# Propagating a finite packet over every reachable slot

A layer of the product graph records one candidate matrix at one slot.
The edge relation need only cover the target packet from a reached
source. This avoids a separate search over bijections of all labels.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Propagation
open scoped Classical

variable {V A : Type} [Fintype V] {seed : V → Prop} {step : V → V → Prop}
  {initial : V × A → Prop} {edge : V × A → V × A → Prop} {good : V → A → Prop}

structure Lift (seed : V → Prop) (step : V → V → Prop)
    (initial : V × A → Prop) (edge : V × A → V × A → Prop) (good : V → A → Prop) : Prop where
  start : ∀ i a, initial (i,a) ↔ seed i ∧ good i a
  sound : ∀ i j a b, closure seed step i → good i a → edge (i,a) (j,b) → step i j ∧ good j b
  onto : ∀ i j, closure seed step i → step i j → ∀ b, good j b → ∃ a, good i a ∧ edge (i,a) (j,b)

theorem Lift.packet [Fintype A] (h : Lift seed step initial edge good) (i : V) (a : A) :
    closure initial edge (i,a) ↔ closure seed step i ∧ good i a := by
  constructor
  · intro p
    refine (universal initial edge (i,a)).mp p
      (fun x => closure seed step x.1 ∧ good x.1 x.2) ⟨?_,?_⟩
    · rintro ⟨j,b⟩ hj
      obtain ⟨u,v⟩ := (h.start j b).mp hj
      exact ⟨(closed seed step).1 j u,v⟩
    rintro ⟨j,b⟩ ⟨k,c⟩ ⟨hj,hb⟩ e
    obtain ⟨r,s⟩ := h.sound _ _ _ _ hj hb e
    exact ⟨(closed seed step).2 _ _ hj r,s⟩
  · rintro ⟨p,w⟩
    suffices z : closure seed step i ∧ ∀ b, good i b → closure initial edge (i,b) from z.2 a w
    refine (universal seed step i).mp p
      (fun j => closure seed step j ∧ ∀ b, good j b → closure initial edge (j,b)) ⟨?_,?_⟩
    · exact fun j hj => ⟨(closed seed step).1 j hj,
        fun b hb => (closed initial edge).1 _ ((h.start j b).mpr ⟨hj,hb⟩)⟩
    rintro j k ⟨hj,ih⟩ e
    refine ⟨(closed seed step).2 _ _ hj e,?_⟩
    intro b hb
    obtain ⟨a',ha',ee⟩ := h.onto j k hj e b hb
    exact (closed initial edge).2 _ _ (ih a' ha') ee

end Holant.Oracle.Propagation
