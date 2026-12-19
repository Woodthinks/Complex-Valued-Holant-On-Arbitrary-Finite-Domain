import Holant.MachineCapacity

/-! Deterministic two-position searches in a compact witness. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Catalogued
open Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} (h : Catalogued enc S d)
variable {c : ∀ x, Certificate (S x).D} {u v : ∀ x, Row (S x).D} {r : X → ℕ}
variable {l i : ∀ x, (S x).I} {s : ∀ x, (S x).D (l x)} {a : ∀ x, (S x).D (i x)}
include h

theorem pairCheck (hu : Tape enc (fun x => (S x).row) u)
    (hl : Tape enc (fun x => (S x).name) l) (hi : Tape enc (fun x => (S x).name) i)
    (hs : Tape enc (fun x => (S x).letter (l x)) s)
    (ha : Tape enc (fun x => (S x).letter (i x)) a) :
    Tests enc (fun x => pairColor (l x) (i x) (u x) = (s x,a x)) :=
  (((h.cell hu hl).eq hs (fun x => (S x).distinct _)).and
    ((h.cell hu hi).eq ha (fun x => (S x).distinct _))).iff
    (fun _ => by simp [pairColor])

theorem pairMatch (hu : Tape enc (fun x => (S x).row) u)
    (hv : Tape enc (fun x => (S x).row) v)
    (hl : Tape enc (fun x => (S x).name) l) (hi : Tape enc (fun x => (S x).name) i) :
    Tests enc (fun x => pairColor (l x) (i x) (u x) = pairColor (l x) (i x) (v x)) :=
  h.pairCheck hu hl hi (h.cell hv hl) (h.cell hv hi)

variable (hc : Tape enc (fun x => (S x).cert) c) (hu : Tape enc (fun x => (S x).row) u)
variable (hr : Counts enc r)
variable (hl : Tape enc (fun x => (S x).name) l) (hi : Tape enc (fun x => (S x).name) i)
include hc hu hr hl hi

theorem reach :
    Tape enc (fun x => Tape.array (S x).table) (fun x =>
      words (S x).L.order (c x) (u x) (r x) (pairColor (l x) (i x)) (Fintype.card (S x).I)) := by
  let f := fun x => words (S x).L.order (c x) (u x) (r x) (pairColor (l x) (i x))
  refine Tape.scan f h.card h.identity.singleton ?_
    ((PolyCost.const _ (d*d)).array h.entries.span) ?_
  · intro Y code q k _ hq hk prev
    have v := h.read q hq
    have maps := ((hc.read q hq).maps.filter (f := fun y m =>
      decide (FixedBefore (S (q y)).L.order (k y) m))
      (fun t _ ht hm => ((v.read t ht).fixed (hk.read _ ht) hm).decide))
    have exp := prev.flatMap (f := fun y g => extensions (S (q y)).L.order (c (q y)) (k y) g)
      (b := fun y => (S (q y)).table) (by
        intro Z src t g ht hg
        apply (maps.read t ht).map
        exact fun w _ hw hm => (v.read (t ∘ w) (ht.read w hw)).compose hm (hg.read w hw))
    have keep := exp.retainBy (fun y m => pairColor (l (q y)) (i (q y)) (Transitions.act m (u (q y))))
      (by
        intro Z src t m n ht hm hn
        have g := h.read (q ∘ t) (hq.read t ht)
        have w := hu.read (q ∘ t) (hq.read t ht)
        exact g.pairMatch (g.act hm w) (g.act hn w) (hl.read _ (hq.read t ht)) (hi.read _ (hq.read t ht)))
    exact (Tape.choose ((hr.read q hq).le hk) keep v.identity.singleton).cong (fun _ => by
      unfold f
      rw [words])
  · intro x k _
    apply Tape.array_bound _ _ _ (fun m _ => (S x).entries.row_bound (h.entries.narrow x) m)
    apply (width_bound _ _ _ _ _ _).trans
    rw [Fintype.card_prod]
    exact Nat.mul_le_mul ((S x).letters_le (h.narrow x) _) ((S x).letters_le (h.narrow x) _)

theorem seek (hs : Tape enc (fun x => (S x).letter (l x)) s)
    (ha : Tape enc (fun x => (S x).letter (i x)) a) :
    Tape enc (fun x => Tape.opt (S x).table)
      (fun x => ClassicalSum.seek (S x).L.order (c x) (u x) (r x) (l x) (i x) (s x) (a x)) := by
  unfold ClassicalSum.seek
  apply (h.reach hc hu hr hl hi).find
  intro Y code t f ht hf
  have g := h.read t ht
  exact (g.pairCheck (g.act hf (hu.read t ht)) (hl.read t ht)
    (hi.read t ht) (hs.read t ht) (ha.read t ht)).decide

end Holant.Oracle.Catalogued
