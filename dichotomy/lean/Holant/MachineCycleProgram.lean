import Holant.MachineCycleStock
import Holant.MachineCycleVisits
import Holant.MachineRouteCode

/-!
# Accessing an arbitrary candidate using its ordinal

Duplicate tickets are harmless. Each prefix belongs to exactly one
trial in the compiled batch, and auxiliary solutions are projected out.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour
open Routing
open scoped Classical

variable {X Y : Type} {enc : X → Word} {src : Y → Word} {n : X → ℕ} {b : ℕ}
variable {G : ∀ x, Guide (n x) b} {p : ∀ x, Path (n x)}

structure PathData (enc : X → Word) {n : X → ℕ} (p : ∀ x, Path (n x)) : Prop where
  steps : Counts enc (fun x => (p x).steps)
  position : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin ((p (r y)).steps+1)),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Tape code (fun _ => endCode) (fun y => (p (r y)).position (i y))

theorem PathData.read (h : PathData enc p) (r : Y → X)
    (hr : Computes src (fun y => enc (r y))) : PathData src (fun y => p (r y)) where
  steps := h.steps.read _ hr
  position a i ha := h.position (r ∘ a) i (hr.read _ ha)

theorem PathData.next (h : PathData enc p) {i : ∀ x, Fin ((p x).steps+1)}
    (hi : Counts enc (fun x => (i x).val)) :
    Tape enc (fun _ => endCode) (fun x => (p x).position (finRotate _ (i x))) := by
  apply h.position id _ (.identity _)
  apply ((hi.add (.const _ 1)).mod (h.steps.add (.const _ 1))).cong
  intro x
  rw [coe_finRotate]
  split
  · next e => rw [e,Fin.val_last,Nat.mod_self]
  · next e => exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last e))

namespace Guided
variable (g : Guided enc G)
include g

theorem tickets :
    Tape enc (fun _ => Tape.array ticketCode) (fun x => (G x).tickets) := by
  have l : Tape enc (fun _ => Tape.array ticketCode) (fun x => Guide.list (n x) b) := by
    apply (Tape.range g.length).flatMap
    intro Y code r i hr hi
    apply (Tape.range (Unary.const code b)).flatMap
    intro Z inp a j ha hj
    apply (Tape.range (g.length.read (r ∘ a) (hr.read _ ha))).map
    intro W t s k hs hk
    exact (hi.read _ (ha.read s hs)).of_pair ((hj.read _ hs).of_pair hk)
  exact l.filter (fun r _ hr ht => ((g.read r hr).good ht).decide)

theorem route {j : ∀ x, Fin (G x).tickets.length}
    (hj : Counts enc (fun x => (j x).val)) :
    PathData enc (fun x => (G x).routeAt (j x)) := by
  have u := g.tickets.getIndex (i := j) hj
  exact ⟨u.snd.snd.finite,fun r _ hr hi => (g.read r hr).place (u.read _ hr) hi⟩

theorem tests {U : X → Type} {c : ∀ x, U x → Word} {T : ∀ x, Path (n x) → Test (U x)}
    {w : ℕ} (f : ∀ {Y : Type} {src : Y → Word} (r : Y → X) (u : ∀ y, Path (n (r y))),
      Computes src (fun y => enc (r y)) → PathData src u →
      (∀ y, (u y).Proper) → (∀ y, (G (r y)).Permits (u y)) →
      Access src (fun y => c (r y)) (fun y => T (r y) (u y)) w) :
    Readable enc c (fun x => (G x).tests (T x)) w where
  count := g.tickets.count
  trial r j hr hj := f r _ hr ((g.read r hr).route (j := j) hj)
    (fun y => ((G (r y)).good (j y)).2)
    (fun y => (G (r y)).permits ((G (r y)).good (j y)))

end Guided
end Holant.Oracle.Tour
