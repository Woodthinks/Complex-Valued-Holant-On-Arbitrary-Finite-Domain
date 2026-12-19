import Holant.MachinePrimitive
import Holant.MachineRingFold

/-! Uniform access for primitive idempotents and their ideals. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Modular
open Residues

variable {X Y : Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {code : Y → Word}

theorem primitive_test {A : X → Type} [∀ x, CommRing (A x)] {e : Index A}
    (r : e.RingOps ε ok enc) {v : ∀ x, A x} (h : e.Item ε ok enc v) :
    Known ε ok enc (fun x => Primitive (v x)) := by
  refine ((h.eq r.zero).not.and (((r.mul h h).eq h).and ?_))
  apply e.all r.clock
  have a := r.read Sigma.fst e.origin
  have t := h.read Sigma.fst e.origin
  have i := e.element (enc := enc) (ε := ε) (ok := ok)
  have d := ((a.mul t i).eq i).and ((a.mul i i).eq i)
  apply (d.not.or ((i.eq a.zero).or (i.eq t))).iff
  intro y
  tauto

variable {K : X → Type} [∀ x, Field (K x)] [∀ x, DecidableEq (K x)] [∀ x, Finite (K x)]
variable {g : ∀ x, Polynomial (K x)} (e : Index (fun x => AdjoinRoot (g x)))
variable (s : ∀ x, Squarefree (g x))

def components : Index (fun x => Factor (g x)) :=
  (e.filter (fun _ a => Primitive a)).rename (fun x => factors (s x))

def segment (q : ∀ x, Factor (g x)) : Index (fun x => AdjoinRoot (q x).val) :=
  (e.filter (fun x a => embed (s x) (q x) 1 * a = a)).rename (fun x => fibre (s x) (q x))

variable {e}
variable (r : e.RingOps ε ok enc)
include r

theorem components_clock : (components e s).Clock ε ok enc :=
  e.filter_clock (fun _ a => Primitive a) r.clock
    (primitive_test (r.read Sigma.fst e.origin) e.element)

theorem components_item (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y)))
    (q : ∀ y, Factor (g (a y))) :
    ((components e s).pull a).Item ε ok code q ↔
      (e.pull a).Item ε ok code (fun y => embed (s (a y)) (q y) 1) :=
  e.filter_item (fun _ u => Primitive u) r.clock
    (primitive_test (r.read Sigma.fst e.origin) e.element) a ha
    (fun y => factors (s (a y)) (q y))

variable {q : ∀ x, Factor (g x)} (hq : e.Item ε ok enc (fun x => embed (s x) (q x) 1))
include hq

theorem segment_clock : (segment e s q).Clock ε ok enc :=
  e.filter_clock (fun x a => embed (s x) (q x) 1 * a = a) r.clock
    ((r.times Sigma.fst e.origin (hq.read _ e.origin) e.element).eq e.element)

theorem segment_item (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y)))
    (v : ∀ y, AdjoinRoot (q (a y)).val) :
    ((segment e s q).pull a).Item ε ok code v ↔
      (e.pull a).Item ε ok code (fun y => embed (s (a y)) (q (a y)) (v y)) :=
  e.filter_item (fun x t => embed (s x) (q x) 1 * t = t) r.clock
    ((r.times Sigma.fst e.origin (hq.read _ e.origin) e.element).eq e.element) a ha
    (fun y => fibre (s (a y)) (q (a y)) (v y))

theorem segment_ops : (segment e s q).RingOps ε ok enc where
  clock := segment_clock s r hq
  zero := (segment_item s r hq id (Builds.identity _) _).mpr
    (r.zero.cong (fun _ => (embed_zero _ _).symm))
  one := (segment_item s r hq id (Builds.identity _) _).mpr hq
  plus := by
    intro Y code a v w ha hv hw
    apply (segment_item s r hq a ha _).mpr
    exact (r.plus a ha ((segment_item s r hq a ha v).mp hv)
      ((segment_item s r hq a ha w).mp hw)).cong (fun _ => (embed_add _ _ _ _).symm)
  times := by
    intro Y code a v w ha hv hw
    apply (segment_item s r hq a ha _).mpr
    exact (r.times a ha ((segment_item s r hq a ha v).mp hv)
      ((segment_item s r hq a ha w).mp hw)).cong (fun _ => (embed_mul _ _ _ _).symm)

theorem segment_read {v : ∀ x, AdjoinRoot (g x)} (h : e.Item ε ok enc v) :
    (segment e s q).Item ε ok enc (fun x => project (q x) (v x)) :=
  (segment_item s r hq id (Builds.identity _) _).mpr
    ((r.mul hq h).cong (fun _ => (embed_project _ _ _).symm))

end Holant.Oracle.Modular
