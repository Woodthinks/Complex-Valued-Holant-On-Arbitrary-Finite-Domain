import Holant.MachineRoutePanel

/-!
# Compiling all route queries

Both the completion and the membership program read the same bounded
scope. The completion program combines the actual pins with a local
enumeration, including for a repeated physical coordinate.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Routing
open Encoding Transitions ClassicalSum

structure Presented {X : Type} (enc : X → Word) {w : ℕ} (P : X → Panel w) (m : ℕ) : Prop where
  inputs : Catalogued enc (fun x => (P x).inputs.schema) w
  lines : Catalogued enc (fun x => (P x).lines.schema) w
  routes : Readable enc (fun x => (P x).inputs.schema.row) (fun x => (P x).batch) w
  small : ∀ x q, ((P x).scope q).length ≤ m
  scope : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (q : ∀ y, (P (r y)).batch.Query),
    Computes code (fun y => enc (r y)) →
    Tape code (fun y => (P (r y)).batch.queryCode) q →
    Tape code (fun y => Tape.array (P (r y)).inputs.name) (fun y => (P (r y)).scope (q y))

namespace Presented
variable {X : Type} {enc : X → Word} {w m : ℕ} {P : X → Panel w}
variable (h : Presented enc P m)
include h

theorem read {Y : Type} {code : Y → Word} (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Presented code (fun y => P (r y)) m where
  inputs := h.inputs.read r hr
  lines := h.lines.read r hr
  routes := h.routes.read r hr
  small y := h.small (r y)
  scope a q ha := h.scope (r ∘ a) q (hr.read _ ha)

theorem physical : Catalogued enc (fun x => (P x).U.schema) w := h.inputs
theorem wires : Catalogued enc (fun x => (P x).V.schema) w := h.lines
theorem extra : Catalogued enc (fun x => (P x).W.schema) w := h.routes.catalog
theorem catalog : Catalogued enc (fun x => (P x).S) w := h.physical.layout h.wires h.extra

theorem neighborhood {q : ∀ x, (P x).batch.Query}
    (hq : Tape enc (fun x => (P x).batch.queryCode) q) :
    Tape enc (fun x => Tape.array (P x).S.name) (fun x => (P x).neighborhood (q x)) := by
  apply Tape.append
  · apply (h.scope id q (.identity _) hq).map
    exact fun _ _ _ hi => hi.inl _
  · apply (h.routes.watch hq).map
    exact fun r _ _ hi => (hi.inr (fun y => (P (r y)).V.name)).inr _

theorem tokens {v : ∀ x, (P x).row} (hv : Tape enc (fun x => (P x).S.row) v) :
    TokenAccess enc (fun x => (P x).batch) (fun x => (P x).aux (v x)) := by
  intro Y code r j i hr hj hi
  have k := h.read r hr
  have z := k.wires.sortedRight k.extra
    (k.physical.sortedRight (k.wires.sortedSum k.extra) (hv.read _ hr))
  have t : Tape code (fun y => (P (r y)).W.name) (fun y => ⟨j y,i y⟩) := hj.field hi
  exact k.extra.cell z t

theorem checks {v : ∀ x, (P x).row} (hv : Tape enc (fun x => (P x).S.row) v) :
    Constraints enc (fun x => (P x).S) (fun x => (P x).jobs (v x)) where
  count := h.routes.jobs.count
  get := by
    intro Y code r i hr hi
    have k := h.read r hr
    have q := k.routes.jobs.getIndex (i := i) hi
    apply k.catalog.bounded (hv.read r hr) (k.neighborhood q)
      (m := m+2) (fun y => (P (r y)).small m (k.small y) _)
    intro Z src a z ha hz
    have u := k.read a ha
    have t := u.physical.sortedLeft (u.wires.sortedSum u.extra) hz
    exact u.routes.check t (u.tokens hz) (q.read a ha)

end Presented
end Holant.Oracle.Routing
