import Holant.MachineRecord
import Holant.MachineSweep

/-!
# Normalized row directions over a varying finite field

The scalar function is supplied by an entry algorithm on complete
rows. A pivot, a direction, and the summation multiplier are computed
by evaluating this algorithm on updated rows.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

variable {X Y : Type} {K : X → Type} {e : Index K} {S : X → Schema}
variable {enc : X → Word} {code : Y → Word} {d : ℕ}
variable {f : ∀ x, Row (S x).D → K x}

structure Entries (enc : X → Word) (S : X → Schema) {K : X → Type} (e : Index K)
    (f : ∀ x, Row (S x).D → K x) : Prop where
  call : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v : ∀ y, Row (S (r y)).D),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).row) v →
    (e.pull r).Item false (fun _ => True) code (fun y => f (r y) (v y))

namespace Entries
variable (a : Entries enc S e f)
include a

theorem read (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Entries code (fun y => S (r y)) (e.pull r) (fun y => f (r y)) where
  call s v hs := a.call (r ∘ s) v (hr.read _ hs)

theorem get {v : ∀ x, Row (S x).D} (hv : Tape enc (fun x => (S x).row) v) :
    e.Item false (fun _ => True) enc (fun x => f x (v x)) :=
  a.call id _ (.identity _) hv

variable [∀ x, Field (K x)] [∀ x, DecidableEq (K x)]
variable {i : ∀ x, (S x).I} {u : ∀ x, Row (S x).D}
variable (g : Catalogued enc S d) (b : e.RingOps false (fun _ => True) enc)
variable (hi : Tape enc (fun x => (S x).name) i) (hu : Tape enc (fun x => (S x).row) u)
include g b hi

include hu in
theorem pivot : Tape enc (fun x => Tape.opt ((S x).letter (i x))) (fun x =>
    ClassicalSum.pivot ((S x).L.values (i x)) (rows (i x) (f x) (u x))) := by
  apply (g.letters hi).find
  intro Y code r t hr ht
  have v := (g.read r hr).update (hu.read _ hr) (hi.read _ hr) ht
  exact ((a.call r _ hr v).eq (b.zero.read r hr)).not.decide

include hu in
theorem direction {z : ∀ x, (S x).D (i x)} (hz : Tape enc (fun x => (S x).letter (i x)) z) :
    e.Item false (fun _ => True) enc (fun x =>
      colorOf ((S x).L.values (i x)) (rows (i x) (f x)) (u x) (z x)) := by
  apply Tape.item
  apply (a.pivot g b hi hu).splitOption
  · intro Y code r hr he
    exact (b.zero.read r hr).tape.cong (fun y => by simp [colorOf,ClassicalSum.direction,he])
  · intro Y code r v hr hv he
    have h := (g.read r hr).update (hu.read _ hr) (hi.read _ hr) hv
    exact ((b.read r hr).div ((a.get (g.update hu hi hz)).read _ hr) (a.call r _ hr h)).tape.cong
      (fun y => by simp only [colorOf,ClassicalSum.direction,he]; rfl)

include hu in
theorem advice :
    Tape enc (fun x => Tape.opt (Tape.pair ((S x).letter (i x)) (e.scalar x)))
      (fun x => ClassicalSum.advice ((S x).L.values (i x)) (rows (i x) (f x) (u x))) := by
  have sum := b.sumLetters g hi (u := fun x =>
      colorOf ((S x).L.values (i x)) (rows (i x) (f x)) (u x))
    (fun r _ hr hz => (a.read r hr).direction (g.read r hr) (b.read r hr)
      (hi.read _ hr) (hu.read _ hr) hz)
  apply (a.pivot g b hi hu).splitOption
  · intro Y code r _ he
    exact (Tape.none _ _).cong (fun y => by simp [ClassicalSum.advice,he])
  · intro Y code r v hr hv he
    have s := sum.read r hr
    exact (Tape.choose (s.eq (b.zero.read _ hr)) (.none _ _)
      (hv.of_pair s.tape).some).cong (fun y => by simp only [ClassicalSum.advice,he]; rfl)

variable [∀ x, Fintype (K x)]

theorem palette :
    Palette enc S (fun x => colorOf ((S x).L.values (i x)) (rows (i x) (f x))) where
  bound := by
    apply (b.clock.pow d).size.smaller
    intro x
    have eq := Fintype.card_congr (e.slot x)
    rw [Fintype.card_fin] at eq
    rw [Fintype.card_fun,← eq]
    exact Nat.pow_le_pow_right Fintype.card_pos ((S x).letters_le (g.narrow x) _)
  same := by
    intro Y code r v w hr hv hw
    have t := g.read r hr
    have j := hi.read r hr
    apply (t.allLetters j (p := fun y z =>
      colorOf ((S (r y)).L.values (i (r y))) (rows (i (r y)) (f (r y))) (v y) z =
      colorOf ((S (r y)).L.values (i (r y))) (rows (i (r y)) (f (r y))) (w y) z) ?_).iff
    · exact fun _ => funext_iff.symm
    · intro Z base s z hs hz
      have k := hr.read s hs
      have q := a.read (r ∘ s) k
      have c := b.read (r ∘ s) k
      have h := g.read (r ∘ s) k
      exact (q.direction h c (hi.read _ k) (hv.read _ hs) hz).eq
        (q.direction h c (hi.read _ k) (hw.read _ hs) hz)

end Entries
end Holant.Oracle
