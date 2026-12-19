import Holant.MachineSearch
import Holant.MachineTables

/-! Cylinder constraints for unary-map entries. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions ClassicalSum ClassicalSum.Learning

theorem Known.test {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
    {p : X → Prop} {f : X → Bool} (h : Known ε ok enc p) (hf : ∀ x, f x = true ↔ p x) :
    Known ε ok enc f := by
  classical
  apply h.decide.cong
  intro x
  exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (hf x).symm)

def Schema.menus (S : Schema) : Menus S.D → Word :=
  S.entries.tuple (fun p => Tape.array (S.letter p.1))

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} {M : ∀ x, Menus (S x).D}
variable {x y : ∀ u, Row (S u).D} {f : ∀ u, Table (S u).D}
variable {q : ∀ u, Pins (Entry (S u).D)}

namespace Catalogued
variable (g : Catalogued enc S d)
include g

theorem menus
    (h : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (p : ∀ u, Sigma (S (r u)).D),
      Computes code (fun u => enc (r u)) → Tape code (fun u => (S (r u)).entries.name) p →
      Tape code (fun u => Tape.array ((S (r u)).letter (p u).1))
        (fun u => M (r u) (p u))) :
    Tape enc (fun u => (S u).menus) M :=
  g.entries.tuple (S := fun u => (S u).entries) (A := fun u (p : Sigma (S u).D) => List ((S u).D p.1))
    (a := fun u (p : Sigma (S u).D) => Tape.array ((S u).letter p.1)) h

theorem menu {p : ∀ u, Sigma (S u).D} (h : Tape enc (fun u => (S u).menus) M)
    (hp : Tape enc (fun u => (S u).entries.name) p) :
    Tape enc (fun u => Tape.array ((S u).letter (p u).1)) (fun u => M u (p u)) :=
  g.entries.access (S := fun u => (S u).entries) (A := fun u (p : Sigma (S u).D) => List ((S u).D p.1))
    (a := fun u (p : Sigma (S u).D) => Tape.array ((S u).letter p.1)) h hp

theorem full : Tape enc (fun u => (S u).menus) (fun u => Learning.full (S u).L) :=
  g.menus (fun r _ hr hp => (g.read r hr).letters hp.base)

theorem passive (h : Tape enc (fun u => (S u).menus) M)
    (hx : Tape enc (fun u => (S u).row) x) (hf : Tape enc (fun u => (S u).table) f) :
    Tests enc (fun u => Passive (M u) (x u) (f u)) := by
  apply g.entries.all
  intro Y code r p hr hp
  have z := g.read r hr
  have t := z.cell (hx.read r hr) hp.base
  apply ((hp.arg.eq t (fun _ => Schema.distinct _ _)).not).imp
  exact (z.menu (h.read r hr) hp).mem
    (z.entries.cell (v := fun w => f (r w)) (hf.read r hr) hp)
    (fun _ => Schema.distinct _ _)

theorem request (hx : Tape enc (fun u => (S u).row) x)
    (hq : Tape enc (fun u => (S u).entries.pins) q) :
    Tape enc (fun u => (S u).pins) (fun u => Learning.request (x u) (q u)) := by
  apply g.pins
  intro Y code r i hr hi
  have z := g.read r hr
  exact z.entries.pin (v := fun w => q (r w)) (hq.read r hr) (hi.entry (z.cell (hx.read r hr) hi))

theorem rangeOf (h : Tape enc (fun u => (S u).menus) M)
    (hx : Tape enc (fun u => (S u).row) x) (hq : Tape enc (fun u => (S u).entries.pins) q)
    (hy : Tape enc (fun u => (S u).row) y) :
    Tape enc (fun u => (S u).table) (fun u => Learning.rangeOf (M u) (x u) (q u) (y u)) := by
  apply g.entries.row
  intro Y code r p hr hp
  have z := g.read r hr
  have t := z.cell (hx.read r hr) hp.base
  have j := z.entries.pin (v := fun w => q (r w)) (hq.read r hr) hp
  unfold Learning.rangeOf
  apply Tape.choose (hp.arg.eq t (fun _ => Schema.distinct _ _)) (z.cell (hy.read r hr) hp.base)
  apply Tape.getD _ hp.arg
  apply (z.menu (h.read r hr) hp).find
  intro Z base s v hs hv
  have inj := fun w => Tape.opt_injective ((S (r (s w))).distinct (p (s w)).1)
  have a := j.read s hs
  apply Known.decide
  exact (a.eq (.none _ _) inj).or (a.eq hv.some inj)

end Catalogued

theorem Callable.cylinder {E : X → Type} {e : ∀ x, E x → Word}
    {Q : ∀ x, Learning.Oracle (E x) (S x).D}
    (h : Callable enc S e Q) (g : Catalogued enc S d)
    (hM : Tape enc (fun u => (S u).menus) M) (hx : Tape enc (fun u => (S u).row) x) :
    Callable enc (fun u => (S u).entries) e
      (fun u => Learning.cylinder (M u) (x u) (Q u)) where
  test := by
    intro Y code r f hr hf
    have t := g.read r hr
    have a := hx.read r hr
    apply (h.test r _ hr (t.act hf a)).map₂ (k := Bool.and)
    exact (t.passive (hM.read _ hr) a hf).test (fun _ => by simp)
  ask := by
    intro Y code r p hr hp
    have t := g.read r hr
    have a := hx.read r hr
    unfold Learning.cylinder
    apply (h.ask r _ hr (t.request a hp)).bind
    intro Z base s w hs hw
    have b := hM.read r hr
    apply Tape.ok
    have m := hw.mapOption (b := fun u => (S (r (s u))).table)
      (f := fun u y => Learning.rangeOf (M (r (s u))) (x (r (s u))) (p (s u)) y)
      (by
        intro W src q y hq hy
        have k := hs.read q hq
        exact (t.read (s ∘ q) k).rangeOf (b.read _ k) (a.read _ k) (hp.read _ k) hy)
    apply m.filterOption
    intro W src q f hq hf
    have k := hs.read q hq
    have z := t.read (s ∘ q) k
    exact ((z.passive (b.read _ k) (a.read _ k) hf).and (z.entries.meets (hp.read _ k) hf)).test
      (fun _ => by simp; intro _; exact Iff.rfl)

end Holant.Oracle
