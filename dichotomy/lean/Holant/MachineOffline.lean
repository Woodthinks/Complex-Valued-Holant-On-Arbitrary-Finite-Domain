import Holant.MachineSeek

/-! A fully compiled pinning routine from a seed and unary transition tables. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Catalogued
open Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} (h : Catalogued enc S d)
variable {c : ∀ x, Certificate (S x).D} (hc : Tape enc (fun x => (S x).cert) c)
variable {l : ∀ x, (S x).I} {s : ∀ x, (S x).D (l x)}
variable (hl : Tape enc (fun x => (S x).name) l)
variable (hs : Tape enc (fun x => (S x).letter (l x)) s)
include h hc

include hl hs in
theorem proposal {k : ∀ x, Key (S x).D} (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => Tape.opt (S x).table)
      (fun x => propose (S x).L.order (c x) (l x) (s x) (k x)) := by
  unfold propose
  apply hc.seed.bindOption
  intro Y code r v hr hv
  have g := h.read r hr
  have c' := hc.read r hr
  have l' := hl.read r hr
  have i := hk.index.read r hr
  have s' := hs.read r hr
  apply (g.seek c' hv (.const _ 0) l' i s' (hk.source.read r hr)).bindOption
  intro Z base q f hq hf
  have t := g.read q hq
  exact t.seek (c'.read _ hq) (t.act hf (hv.read _ hq)) ((g.place i).read _ hq)
    (l'.read _ hq) (i.read _ hq) (s'.read _ hq) ((hk.target.read _ hr).read _ hq)

include hl hs in
theorem onePin :
    Tape enc (fun x => (S x).cert)
      (fun x => pinOne (S x).L.order (c x) (S x).L.keys (l x) (s x)) := by
  unfold Tape Schema.cert pinOne
  apply Builds.field
  · apply Tape.build
    apply hc.seed.bindOption
    intro Y code r u hr hu
    have g := h.read r hr
    have j := hl.read r hr
    have t := hs.read r hr
    apply (g.seek (hc.read r hr) hu (.const _ 0) j j t t).mapOption
    exact fun q _ hq hf => (g.read q hq).act hf (hu.read q hq)
  · apply Tape.build
    apply h.keys.filterMap
    exact fun r _ hr hk => (h.read r hr).proposal (hc.read _ hr)
      (hl.read _ hr) (hs.read _ hr) hk

theorem manyPins {p : ∀ x, Pins (S x).D} (hp : Tape enc (fun x => (S x).pins) p) :
    Tape enc (fun x => (S x).cert)
      (fun x => pinMany (S x).L.order (c x) (S x).L.keys (p x) (S x).L.indices) := by
  let f := fun x => pinMany (S x).L.order (c x) (S x).L.keys (p x)
  refine h.indices.suffixes f hc ?_ (h.certSize (hc.maps.count.size.add h.keys.count.size)) ?_
  · intro Y code r i is hr hi _ prev
    have g := h.read r hr
    apply (g.pin (hp.read r hr) hi).splitOption
    · intro Z base q hq e
      exact (prev.read q hq).cong (fun z => by unfold f; rw [pinMany,e])
    · intro Z base q v hq hv e
      exact ((g.read q hq).onePin (prev.read q hq) (hi.read q hq) hv).cong
        (fun z => by unfold f; rw [pinMany,e])
  · intro x k _
    apply (S x).cert_bound (h.narrow x)
    exact (pinMany_size _ _ _ _ _).trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))

theorem offline {p : ∀ x, Pins (S x).D} (hp : Tape enc (fun x => (S x).pins) p) :
    Tape enc (fun x => Tape.opt (S x).row)
      (fun x => Learning.offline (S x).L (c x) (p x)) :=
  (h.manyPins hc hp).seed

end Holant.Oracle.Catalogued
