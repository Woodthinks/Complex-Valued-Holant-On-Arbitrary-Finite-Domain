import Holant.MachineOffline

/-! Uniform interfaces for row tests and pinning routines. They remain
available in nested calls carrying additional workspace. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions ClassicalSum

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Schema}
variable {E : X → Type} {e : ∀ x, E x → Word}

def Checkable (enc : X → Word) (S : X → Schema) (t : ∀ x, Row (S x).D → Bool) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, Row (S (r y)).D),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).row) v →
    Tests code (fun y => t (r y) (v y))

def Searchable (enc : X → Word) (S : X → Schema) (q : ∀ x, Search (S x).D) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (r : Y → X) (p : ∀ y, Pins (S (r y)).D),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).pins) p →
    Tape code (fun y => Tape.opt (S (r y)).row) (fun y => q (r y) (p y))

structure Callable (enc : X → Word) (S : X → Schema) {E : X → Type}
    (e : ∀ x, E x → Word) (Q : ∀ x, Learning.Oracle (E x) (S x).D) : Prop where
  test : Checkable enc S (fun x => (Q x).test)
  ask : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (p : ∀ y, Pins (S (r y)).D),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).pins) p →
    Tape code (fun y => Tape.err (e (r y)) (Tape.opt (S (r y)).row))
      (fun y => (Q (r y)).ask (p y))

variable {Q : ∀ x, Learning.Oracle (E x) (S x).D} {q : ∀ x, Search (S x).D}
variable {t : ∀ x, Row (S x).D → Bool} {d : ℕ}

theorem Checkable.read (h : Checkable enc S t) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Checkable code (fun y => S (r y)) (fun y => t (r y)) :=
  fun s v hs => h (r ∘ s) v (hr.read s hs)

theorem Searchable.read (h : Searchable enc S q) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Searchable code (fun y => S (r y)) (fun y => q (r y)) :=
  fun s v hs => h (r ∘ s) v (hr.read s hs)

theorem Callable.read (h : Callable enc S e Q) (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Callable code (fun y => S (r y)) (fun y => e (r y)) (fun y => Q (r y)) where
  test := fun s v hs => h.test (r ∘ s) v (hr.read s hs)
  ask s v hs := h.ask (r ∘ s) v (hr.read s hs)

theorem Callable.slice (h : Callable enc S e Q) (g : Catalogued enc S d)
    {p : ∀ x, Pins (S x).D} (hp : Tape enc (fun x => (S x).pins) p) :
    Callable enc S e (fun x => Learning.slice (Q x) (p x)) where
  test := by
    intro Y code r v hr hv
    exact (h.test r v hr hv).map₂ ((g.read r hr).meets (hp.read _ hr) hv).decide Bool.and
  ask := by
    intro Y code r w hr hw
    have a := g.read r hr
    unfold Learning.slice
    apply (h.ask r _ hr (a.combine (hp.read _ hr) hw)).bind
    intro Z src s b hs hb
    apply Tape.ok
    apply hb.filterOption
    intro W input u v hu hv
    exact ((a.read (s ∘ u) (hs.read _ hu)).meets (hw.read _ (hs.read _ hu)) hv).decide

theorem Searchable.raw (h : Searchable enc S q) (ht : Checkable enc S t) :
    Callable enc S (fun _ => (Empty.elim : Empty → Word))
      (fun x => Learning.raw (t x) (q x)) where
  test := ht
  ask r p hr hp := (h r p hr hp).ok _

theorem Searchable.test (h : Searchable enc S q) (g : Catalogued enc S d) :
    Checkable enc S (fun x => Learning.memberTest (q x)) := by
  intro Y code r v hr hv
  apply Tape.isSome
  apply h r _ hr
  apply (g.read r hr).pins
  intro Z src s j hs hj
  exact (((g.read r hr).read s hs).cell (hv.read _ hs) hj).some

theorem Searchable.asOracle (h : Searchable enc S q) (g : Catalogued enc S d) :
    Callable enc S (fun _ => (Empty.elim : Empty → Word))
      (fun x => Learning.asOracle (q x)) := h.raw (h.test g)

theorem Callable.extract {R : ∀ x, Learning.Oracle Empty (S x).D}
    (h : Callable enc S (fun _ => (Empty.elim : Empty → Word)) R) :
    Searchable enc S (fun x => Learning.extract (R x)) := by
  intro Y code r p hr hp
  apply (h.ask r p hr hp).splitExcept
  · intro Z src s v _ _ _
    exact (Tape.none _ _).cong (fun z => (v z).elim)
  · intro Z src s v _ hv eq
    exact hv.cong (fun z => by simp [Learning.extract,eq])

theorem Catalogued.searchable (h : Catalogued enc S d) {c : ∀ x, Certificate (S x).D}
    (hc : Tape enc (fun x => (S x).cert) c) :
    Searchable enc S (fun x => Learning.offline (S x).L (c x)) :=
  fun r _ hr hp => (h.read r hr).offline (hc.read _ hr) hp

end Holant.Oracle
