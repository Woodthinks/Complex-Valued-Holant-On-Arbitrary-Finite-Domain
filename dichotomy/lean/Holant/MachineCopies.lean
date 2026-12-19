import Holant.MachineFamily
import Holant.MachineGather

/-! Independent copies can be queried as one constraint even when
the number of occurrences varies with the instance. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema}
variable {d : ℕ} {n : X → ℕ} {i : ∀ x, Fin (n x)}

theorem Tape.copyName {j : ∀ x, (S x).I} (hi : Counts enc (fun x => (i x).val))
    (hj : Tape enc (fun x => (S x).name) j) :
    Tape enc (fun x => ((S x).copies (n x)).name) (fun x => (i x,j x)) :=
  hi.field hj.build

theorem Tape.copyNumber {u : ∀ x, Fin (n x) × (S x).I}
    (hu : Tape enc (fun x => ((S x).copies (n x)).name) u) :
    Counts enc (fun x => (u x).1.val) := hu.build.fst

theorem Tape.copyOriginal {u : ∀ x, Fin (n x) × (S x).I}
    (hu : Tape enc (fun x => ((S x).copies (n x)).name) u) :
    Tape enc (fun x => (S x).name) (fun x => (u x).2) := hu.build.snd

theorem Tape.sectionGet {A : X → Type} {a : ∀ x, A x → Word} {f : ∀ x, Fin (n x) → A x}
    (h : Tape enc (fun x => sectionCode (a x) (n := n x)) f)
    (hi : Counts enc (fun x => (i x).val)) : Tape enc a (fun x => f x (i x)) := by
  have t : Tape enc (fun x => array (a x)) (fun x => List.ofFn (f x)) := h
  exact (t.getElem hi (fun x => by rw [List.length_ofFn]; exact (i x).isLt)).cong
    (fun x => by simp)

namespace Catalogued
variable (g : Catalogued enc S d) (hn : Counts enc n)
include g hn

theorem readCopy {v : ∀ x, Row (Learning.Copies (S x).D (n x))}
    (hv : Tape enc (fun x => ((S x).copies (n x)).row) v)
    (hi : Counts enc (fun x => (i x).val)) :
    Tape enc (fun x => (S x).row) (fun x => Learning.read (v x) (i x)) := by
  apply g.row
  intro Y code r j hr hj
  exact ((g.copies hn).read r hr).cell (v := fun y => v (r y)) (hv.read _ hr)
    (Tape.copyName (i := fun y => i (r y)) (hi.read _ hr) hj)

theorem unpack {p : ∀ x, Pins (Learning.Copies (S x).D (n x))}
    (hp : Tape enc (fun x => ((S x).copies (n x)).pins) p)
    (hi : Counts enc (fun x => (i x).val)) :
    Tape enc (fun x => (S x).pins) (fun x => Learning.unpack (p x) (i x)) := by
  apply g.pins
  intro Y code r j hr hj
  exact ((g.copies hn).read r hr).pin (v := fun y => p (r y)) (hp.read _ hr)
    (Tape.copyName (i := fun y => i (r y)) (hi.read _ hr) hj)

theorem assemble {v : ∀ x, Fin (n x) → Row (S x).D}
    (hv : Tape enc (fun x => Tape.sectionCode (S x).row (n := n x)) v) :
    Tape enc (fun x => ((S x).copies (n x)).row) (fun x => Learning.assemble (v x)) := by
  apply (g.copies hn).row
  intro Y code r j hr hj
  have t := (hv.read r hr).sectionGet (i := fun y => (j y).1) hj.copyNumber
  exact (g.read r hr).cell (v := fun y => v (r y) (j y).1) t hj.copyOriginal

theorem samePins {p : ∀ x, Pins (S x).D} (hp : Tape enc (fun x => (S x).pins) p) :
    Tape enc (fun x => ((S x).copies (n x)).pins)
      (fun x => Learning.samePins (n x) (p x)) := by
  apply (g.copies hn).pins
  intro Y code r j hr hj
  exact (g.read r hr).pin (v := fun y => p (r y)) (hp.read _ hr) hj.copyOriginal

end Catalogued

theorem Family.independent {E : X → Type} {e : ∀ x, E x → Word}
    {Q : ∀ x, Fin (n x) → Learning.Oracle (E x) (S x).D}
    (h : Family enc S e Q) (g : Catalogued enc S d) (hn : Counts enc n) :
    Callable enc (fun x => (S x).copies (n x)) e (fun x => Learning.independent (Q x)) := by
  constructor
  · intro Y code r v hr hv
    apply (Tape.range (hn.read r hr)).all
    intro Z src t i ht hi
    have k := hr.read t ht
    exact (h (r ∘ t) i k hi).test id _ (.identity _)
      ((g.read (r ∘ t) k).readCopy (hn.read _ k) (hv.read t ht) hi)
  · intro Y code r p hr hp
    let m := fun y => n (r y)
    have b := Builds.base (ε := false) (ok := fun _ => True) code m
    have k := hr.read Sigma.fst b
    have j := Unary.index (ε := false) (ok := fun _ => True) code m
    have q := (g.read (r ∘ Sigma.fst) k).unpack (hn.read _ k) (hp.read _ b)
      (i := fun y => y.2) j
    have t := (h (r ∘ Sigma.fst) (fun y => y.2) k j).ask id _ (.identity _) q
    unfold Learning.independent
    apply (Tape.collect (a := fun y => (S (r y)).row) (e := fun y => e (r y))
      (f := fun y i => (Q (r y) i).ask (Learning.unpack (p y) i)) (hn.read r hr) t).bind
    intro Z src z w hz hw
    apply Tape.ok
    apply hw.mapOption
    intro W bytes u v hu hv
    have ht := (hr.read z hz).read u hu
    exact (g.read (r ∘ z ∘ u) ht).assemble (hn.read _ ht) hv

end Holant.Oracle
