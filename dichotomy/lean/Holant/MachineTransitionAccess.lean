import Holant.MachineTransitionLocal
import Holant.MachineTransitionSource
import Holant.MachineCycleProgram

/-!
# Compiling all routes from local matrix tables

One code path serves every candidate. The start, incoming and outgoing
positions are read directly from its representative ticket.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Routing Tour

variable {U : Type} {enc : U → Word} {K X I : U → Type} {e : Index K}
variable {n : U → ℕ} {b d w : ℕ} {x : ∀ u, X u → Word}
variable {T : ∀ u, Local (X u) (I u) (n u) b d (K u)}

structure Locally (enc : U → Word) {X I K : U → Type} {n : U → ℕ}
    (x : ∀ u, X u → Word) (e : Index K)
    (T : ∀ u, Local (X u) (I u) (n u) b d (K u)) : Prop where
  initial : ∀ {Y : Type} {code : Y → Word} (r : Y → U) (i : ∀ y, End (n (r y))),
    Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) i →
    Tape code (fun y => Tape.array (keyCode (e.scalar (r y)))) (fun y => (T (r y)).initial (i y))
  options : ∀ {Y : Type} {code : Y → Word} (r : Y → U) (i j : ∀ y, End (n (r y))),
    Computes code (fun y => enc (r y)) → Tape code (fun _ => endCode) i →
    Tape code (fun _ => endCode) j →
    Tape code (fun y => Tape.array (keyCode (e.scalar (r y))))
      (fun y => (T (r y)).options (i y) (j y))
  enter : ∀ {Y : Type} {code : Y → Word} (r : Y → U) (i : ∀ y, End (n (r y)))
    (z : ∀ y, X (r y)), Computes code (fun y => enc (r y)) →
    Tape code (fun _ => endCode) i → Tape code (fun y => x (r y)) z →
    Tape code (fun y => Tape.opt (keyCode (e.scalar (r y))))
      (fun y => (T (r y)).enter (i y) (z y))
  action : ∀ {Y : Type} {code : Y → Word} (r : Y → U) (i j : ∀ y, End (n (r y)))
    (z : ∀ y, X (r y)), Computes code (fun y => enc (r y)) →
    Tape code (fun _ => endCode) i → Tape code (fun _ => endCode) j →
    Tape code (fun y => x (r y)) z →
    Tape code (fun y => Tape.opt (keyCode (e.scalar (r y))))
      (fun y => (T (r y)).action (i y) (j y) (z y))

namespace Locally
variable (h : Locally enc x e T)
include h

theorem read {Y : Type} {src : Y → Word} (r : Y → U) (hr : Computes src (fun y => enc (r y))) :
    Locally src (fun y => x (r y)) (e.pull r) (fun y => T (r y)) where
  initial a i ha := h.initial (r ∘ a) i (hr.read _ ha)
  options a i j ha := h.options (r ∘ a) i j (hr.read _ ha)
  enter a i z ha := h.enter (r ∘ a) i z (hr.read _ ha)
  action a i j z ha := h.action (r ∘ a) i j z (hr.read _ ha)

theorem source {p : ∀ u, Tour.Path (n u)} (l : PathData enc p) :
    Source enc x e (fun u => ((T u).data (p u)).schedule) where
  steps := l.steps.add (.const _ 1)
  initial := h.initial id _ (.identity _) (l.position id (fun _ => 0) (.identity _) (.const _ 0))
  options r i hr hi := h.options r _ _ hr (l.position r i hr hi)
    ((l.read r hr).next (i := i) hi)
  enter r z hr := h.enter r _ z hr (l.position r (fun _ => 0) hr (.const _ 0))
  action r i z hr hi := h.action r _ _ z hr (l.position r i hr hi)
    ((l.read r hr).next (i := i) hi)

variable [∀ u, Field (K u)] [∀ u, DecidableEq (K u)]

theorem readable {G : ∀ u, Guide (n u) b} (g : Guided enc G)
    (f : e.RingOps false (fun _ => True) enc) (a : ∀ u, (T u).Limited (G u) w) :
    Readable enc x (fun u => (T u).batch (G u)) w := by
  apply g.tests (T := fun u p => ((T u).data p).schedule.run.test)
  intro Y src r p hr hp pr pv
  exact ((h.read r hr).source hp).compile (f.read r hr) (fun y => a _ (p y) (pr y) (pv y))

end Locally
end Holant.Oracle.Transfer
