import Holant.MachineExplore

/-! Compiling an additional pin from the current shared family. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum Traceback
variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {t : ∀ x, Row (S x).D → Bool} {c : ∀ x, Learning.Proposals (S x).D}
variable {p : ∀ x, Pins (S x).D} {l : ∀ x, (S x).I} {s : ∀ x, (S x).D (l x)}
variable (a : Predictions enc S c) (h : Catalogued enc S d) (f : Checkable enc S t)
variable (hl : Tape enc (fun x => (S x).name) l)
variable (hs : Tape enc (fun x => (S x).letter (l x)) s)
include h f hl hs

include a in
theorem Predictions.trial {k : ∀ x, Key (S x).D} (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => Tape.err (S x).row (Tape.opt (S x).tracker)) (fun x =>
      Traceback.trial (S x).L.order (t x) (c x) (l x) (s x) (k x)) := by
  apply a.seed.splitOption
  · intro Y code r _ he
    simp only [Traceback.trial,he]
    exact (Tape.none _ _).ok _
  · intro Y code r v hr hv he
    have j := hk.read r hr
    have b := h.read r hr
    simp only [Traceback.trial,he]
    apply ((a.read r hr).pick (t := fun y => t (r y)) b (f.read r hr) hv (hl.read _ hr)
      j.index (.const _ 0) (hs.read _ hr) j.source).bind
    intro Z src q z hq hz
    apply hz.splitOption
    · intro W inp w _ he'
      simp only [he']
      exact (Tape.none _ _).ok _
    · intro W inp w v' hw hv' he'
      simp only [he']
      have m := hq.read w hw
      have n := hr.read (q ∘ w) m
      have d' := h.read (r ∘ q ∘ w) n
      have i := hk.read (r ∘ q ∘ w) n
      exact (a.read (r ∘ q ∘ w) n).pick (t := fun y => t (r (q (w y)))) d'
        (f.read _ n) (d'.act hv'.track (hv.read _ m)) (hl.read _ n)
        i.index (d'.place i.index) (hs.read _ n) i.target

include a in
theorem Predictions.initialRow :
    Tape enc (fun x => Tape.err (S x).row (Tape.opt (S x).row)) (fun x =>
      Traceback.initialRow (S x).L.order (t x) (c x) (l x) (s x)) := by
  apply a.seed.splitOption
  · intro Y code r _ he
    simp only [Traceback.initialRow,he]
    exact (Tape.none _ _).ok _
  · intro Y code r v hr hv he
    have i := hl.read r hr
    have b := h.read r hr
    simp only [Traceback.initialRow,he]
    apply ((a.read r hr).pick (t := fun y => t (r y)) b (f.read r hr) hv i i
      (.const _ 0) (hs.read _ hr) (hs.read _ hr)).bind
    intro Z src q z hq hz
    apply Tape.ok
    apply hz.mapOption
    intro W inp w v' hw hv'
    have m := hq.read w hw
    exact (b.read (q ∘ w) m).act hv'.track (hv.read _ m)

theorem Checkable.pin {v : ∀ x, State (S x).D} {is : ∀ x, List (S x).I}
    (hp : Tape enc (fun x => (S x).pins) p)
    (hv : Tape enc (fun x => (S x).ledger) v)
    (hi : Tape enc (fun x => Tape.array (S x).name) is) :
    Tape enc (fun x => Tape.err (S x).row (S x).ledger) (fun x =>
      Traceback.pin (S x).L.order (t x) (p x) (S x).L.keys (v x) (is x) (l x) (s x)) := by
  let t' := fun x => Learning.pinCheck (t x) (p x) (is x)
  have q : Checkable enc S t' := f.pinCheck h hp hi
  have b := f.predictions h hp hv
  have w : Tape enc (fun x => Tape.err (S x).row (Tape.array (Tape.opt (S x).tracker)))
      (fun x => Learning.batch
        (Traceback.trial (S x).L.order (t' x) (snapshot (t x) (p x) (v x)) (l x) (s x))
        (S x).L.keys) := by
    apply h.keys.batch
    intro Y code r k hr hk
    exact (b.read r hr).trial (t := fun y => t' (r y)) (h.read r hr) (q.read r hr)
      (hl.read _ hr) (hs.read _ hr) hk
  dsimp only [Traceback.pin]
  apply (b.initialRow (t := t') h @q hl hs).bind
  intro Y code r z hr hz
  apply (w.read r hr).bind
  intro Z src j gs hj hg
  have m := hr.read j hj
  have k := hg.filterMap (f := fun _ => id) (b := fun y => (S (r (j y))).tracker)
    (fun _ _ _ hw => hw)
  exact ((hz.read _ hj).of_pair
    (((hi.read _ m).of_pair k).cons (hv.snd.read _ m))).ok _

end Holant.Oracle
