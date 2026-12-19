import Holant.MachineAssess
import Holant.ClassicalSummation

/-!
# Sweeping arbitrary computable colors

The number of retained rows is at most the number of colors. This
bound needs no correctness promise on the relation oracle. For a
fixed sort width and polynomial-size field it applies to the entire
space of local directions.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum

namespace Sweep
variable {ι C : Type} {D : ι → Type} [Fintype ι]

theorem extension [DecidableEq ι] (o : OrderOf ι) (i : ι) (x : Row D) (a : D i) :
    Learning.prescribe (Learning.before o i) x i a = ClassicalSum.extend o i x a := by
  funext j
  unfold Learning.prescribe Learning.onSet ClassicalSum.extend
  by_cases e : j = i
  · subst j
    simp
  · rw [Function.update_of_ne e]
    simp only [Learning.before_iff,o.injective.eq_iff,e,↓reduceDIte]

theorem length [Fintype C] [DecidableEq C] (o : OrderOf ι)
    (l : (i : ι) → List (D i)) (q : Search D) (c : Row D → C) (k : ℕ) :
    (level o l q c k).length ≤ Fintype.card C := by
  have e := List.toFinset_card_of_nodup (level_nodup o l (Q := q) c k)
  rw [List.length_map] at e
  exact e.symm.le.trans (Finset.card_le_univ _)

end Sweep

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Schema} {d : ℕ}
variable {q : ∀ x, Search (S x).D} {p : ∀ x, Pins (S x).D}
variable {i : ∀ x, (S x).I} {l : ∀ x, List (Row (S x).D)}
variable {C : X → Type} [∀ x, Fintype (C x)] [∀ x, DecidableEq (C x)]
variable {c : ∀ x, Row (S x).D → C x}

structure Palette (enc : X → Word) (S : X → Schema) {C : X → Type} [∀ x, Fintype (C x)]
    (c : ∀ x, Row (S x).D → C x) : Prop where
  bound : PolyCost (fun x => (enc x).length) (fun x => Fintype.card (C x))
  same : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v w : ∀ y, Row (S (r y)).D),
    Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).row) v →
    Tape code (fun y => (S (r y)).row) w → Tests code (fun y => c (r y) (v y) = c (r y) (w y))

omit [∀ x, DecidableEq (C x)] in
theorem Palette.read (h : Palette enc S c) (r : Y → X)
    (hr : Computes code (fun y => enc (r y))) :
    Palette code (fun y => S (r y)) (fun y => c (r y)) where
  bound := hr.length.trans (by obtain ⟨p,hp⟩ := h.bound; exact ⟨p,fun y => hp (r y)⟩)
  same s _ _ hs := h.same (r ∘ s) _ _ (hr.read _ hs)

variable (a : Searchable enc S q) (h : Catalogued enc S d)
include h

theorem Catalogued.plan (hi : Tape enc (fun x => (S x).name) i)
    (hl : Tape enc (fun x => Tape.array (S x).row) l) :
    Tape enc (fun x => Tape.array (S x).pins)
      (fun x => ClassicalSum.plan (S x).L.order (S x).L.values (i x) (l x)) := by
  apply hl.flatMap
  intro Y code r v hr hv
  apply ((h.letters hi).read r hr).map
  intro Z src s u hs hu
  have z := hr.read s hs
  have b := h.read (r ∘ s) z
  have j := hi.read (r ∘ s) z
  exact (b.prescribe (b.onSet (b.before j) (hv.read _ hs)) j hu.some).cong
    (fun _ => Sweep.extension _ _ _ _)

include a

theorem Searchable.restricted (hp : Tape enc (fun x => (S x).pins) p) :
    Searchable enc S (fun x => ClassicalSum.restricted (q x) (p x)) := by
  intro Y code r v hr hv
  have b := h.read r hr
  apply (a r _ hr (b.combine (hp.read _ hr) hv)).filterOption
  exact fun s _ hs hw => ((b.read s hs).meets (hv.read _ hs) hw).decide

theorem Searchable.projected (hi : Tape enc (fun x => (S x).name) i) :
    Searchable enc S (fun x => ClassicalSum.projected (i x) (q x)) := by
  intro Y code r v hr hv
  have b := h.read r hr
  have j := hi.read r hr
  apply (a r _ hr (b.prescribe hv j (.none _ _))).mapOption
  intro Z src t u ht hu
  have w := b.read t ht
  have k := j.read t ht
  exact w.update hu k (((b.pin hv j).read t ht).getD (w.cell hu k))

theorem Searchable.sweep (b : Palette enc S c) :
    Tape enc (fun x => Tape.array (S x).row)
      (fun x => ClassicalSum.sweep (S x).L.order (S x).L.values (q x) (c x)) := by
  let w := fun x => ClassicalSum.level (S x).L.order (S x).L.values (q x) (c x)
  refine Tape.scan w h.card (a id _ (.identity _) h.emptyPins).toList ?_
    (b.bound.array h.span) ?_
  · intro Y code r k lt hr hk prev
    have g := h.read r hr
    have j := g.select (j := fun y => ⟨k y,lt y⟩) hk
    have u := (g.plan j prev).filterMap (b := fun y => (S (r y)).row)
      (f := fun y => q (r y)) (fun s _ hs hv => a (r ∘ s) _ (hr.read _ hs) hv)
    apply (u.retainBy (fun y => c (r y))
      (fun s _ _ hs => b.same (r ∘ s) _ _ (hr.read _ hs))).cong
    intro y
    unfold w
    rw [level]
    simp only [lt y,↓reduceDIte]
  · intro x k _
    exact Tape.array_bound _ _ (Sweep.length _ _ _ _ _) (fun _ _ => (S x).row_bound (h.narrow x) _)

theorem Searchable.select {t : ∀ x, Row (S x).D → Bool} (b : Palette enc S c)
    (f : Checkable enc S t) :
    Searchable enc S (fun x => ClassicalSum.select (S x).L.order (S x).L.values (q x) (c x) (t x)) := by
  intro Y code r v hr hv
  have z : Searchable code (fun y => S (r y)) (fun y => q (r y)) := a.read r hr
  have g := h.read r hr
  have j : Searchable code (fun y => S (r y))
      (fun y => ClassicalSum.restricted (q (r y)) (v y)) := z.restricted g hv
  exact (j.sweep g (b.read _ hr)).find (fun s w hs => f (r ∘ s) w (hr.read _ hs))

end Holant.Oracle
