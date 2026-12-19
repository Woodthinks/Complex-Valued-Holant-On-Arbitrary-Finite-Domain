import Holant.MachineAudit
import Holant.MachineBatch
import Holant.MachineSearch

/-! Code for a one-step failure locator. No function space is stored. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum Traceback

namespace Tape

theorem atOpt {X : Type} {enc : X → Word} {A : X → Type} {a : ∀ x, A x → Word}
    {l : ∀ x, List (A x)} {i : X → ℕ} (h : Tape enc (fun x => array (a x)) l)
    (hi : Counts enc i) : Tape enc (fun x => opt (a x)) (fun x => (l x)[i x]?) := by
  apply cases _ (hi.lt h.count)
  · exact ((h.read Subtype.val (.identity _)).getElem (hi.pullback Subtype.val)
      (fun y => y.property)).some.cong (fun y => (List.getElem?_eq_getElem y.property).symm)
  · exact (none _ _).cong (fun y => (List.getElem?_eq_none (Nat.le_of_not_lt y.property)).symm)

theorem array_entry {A : Type} (a : A → Word) {l : List A} {v : A} (h : v ∈ l) :
    (a v).length ≤ (array a l).length := by
  have t := array_mono a (List.singleton_sublist.mpr h)
  rw [array_cons] at t
  omega

end Tape

namespace Schema
variable (S : Schema)
def tracker (g : Trail S.D) : Word :=
  push (S.table g.table) (Tape.array (Tape.pair S.table unary) g.back)

abbrev cursor := Tape.pair (Tape.opt unary) S.row
abbrev layer := Tape.pair (Tape.array S.name) (Tape.array S.tracker)
abbrev bank := Tape.array S.layer

end Schema

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {t : ∀ x, Row (S x).D → Bool} {p : ∀ x, Pins (S x).D}
variable {g : ∀ x, Trail (S x).D} {u : ∀ x, Row (S x).D}
variable {c : ∀ x, Cursor (S x).D} {b : ∀ x, Bank (S x).D}

theorem Tape.track (h : Tape enc (fun x => (S x).tracker) g) :
    Tape enc (fun x => (S x).table) (fun x => (g x).table) := h.build.fst

theorem Tape.links (h : Tape enc (fun x => (S x).tracker) g) :
    Tape enc (fun x => Tape.array (Tape.pair (S x).table unary)) (fun x => (g x).back) :=
  h.build.snd

theorem Tape.start {w : ∀ x, Table (S x).D} (hw : Tape enc (fun x => (S x).table) w) :
    Tape enc (fun x => (S x).tracker) (fun x => Traceback.start (w x)) :=
  hw.build.field (Tape.nil _ _).build

theorem Tape.tables (hb : Tape enc (fun x => (S x).bank) b) :
    Tape enc (fun x => Tape.array (S x).table) (fun x => Traceback.tables (b x)) := by
  apply (hb.head.elimOption (fun _ v => v.2.map Trail.table) (Tape.nil _ _)
    (fun _ _ _ hv => hv.snd.map (fun _ _ _ ht => ht.track))).cong
  intro x
  cases b x <;> rfl

theorem Catalogued.attachLink (h : Catalogued enc S d)
    (hg : Tape enc (fun x => (S x).tracker) g)
    {z : ∀ x, Link (S x).D} (hz : Tape enc (fun x => Tape.pair (S x).table unary) z) :
    Tape enc (fun x => (S x).tracker) (fun x => extend (g x) (z x)) :=
  (h.compose hz.fst hg.track).build.field ((hg.track.of_pair hz.snd).cons hg.links).build

theorem Catalogued.expandTrail (h : Catalogued enc S d)
    {l : ∀ x, List (Table (S x).D)} {v : ∀ x, List (Trail (S x).D)} {k : X → ℕ}
    (hl : Tape enc (fun x => Tape.array (S x).table) l)
    (hk : Counts enc k) (hv : Tape enc (fun x => Tape.array (S x).tracker) v) :
    Tape enc (fun x => Tape.array (S x).tracker)
      (fun x => extendAll (S x).L.order (l x) (k x) (v x)) := by
  have m : Tape enc (fun x => Tape.array (Tape.pair (S x).table unary))
      (fun x => tags (l x)) := by
    apply Tape.ofFn hl.count
    let n := fun x => (l x).length
    have i := Unary.index (ε := false) (ok := fun _ => True) enc n
    exact ((hl.read Sigma.fst (Builds.base enc n)).getIndex (i := Sigma.snd) i).build.field i
  have w := m.filter (f := fun x z => decide (FixedBefore (S x).L.order (k x) z.1))
    (fun r _ hr hz => ((h.read r hr).fixed (hk.read _ hr) hz.fst).decide)
  unfold extendAll
  apply hv.flatMap
  intro Y code r a hr ha
  apply (w.read r hr).map
  intro Z src q z hq hz
  exact (h.read (r ∘ q) (hr.read q hq)).attachLink (ha.read _ hq) hz

variable (f : Checkable enc S t) (h : Catalogued enc S d)
include f h

theorem Checkable.pinCheck {is : ∀ x, List (S x).I} (hp : Tape enc (fun x => (S x).pins) p)
    (hi : Tape enc (fun x => Tape.array (S x).name) is) :
    Checkable enc S (fun x => Learning.pinCheck (t x) (p x) (is x)) := by
  intro Y code r w hr hw
  unfold Learning.pinCheck
  apply (f r w hr hw).map₂ _ Bool.and
  apply (hi.read r hr).all
  intro Z src q i hq hj
  have k := hr.read q hq
  exact ((h.read (r ∘ q) k).compatible (hp.read _ k) (hw.read _ hq) hj).decide

theorem Checkable.jump (hg : Tape enc (fun x => (S x).tracker) g)
    (hu : Tape enc (fun x => (S x).row) u) :
    Tape enc (fun x => (S x).cursor) (fun x => jump (t x) (g x) (u x)) := by
  have z := hg.links.find (p := fun x l => t x (act l.1 (u x)))
    (fun r _ hr hl => f r _ hr ((h.read r hr).act hl.fst (hu.read _ hr)))
  apply z.splitOption
  · intro Y code r hr he
    exact ((Tape.none _ (fun _ => unary)).of_pair (hu.read r hr)).cong
      (fun y => by simp [Traceback.jump,he])
  · intro Y code r l hr hl he
    exact (hl.snd.some.of_pair ((h.read r hr).act hl.fst (hu.read _ hr))).cong
      (fun y => by simp [Traceback.jump,he])

theorem Checkable.step {v : ∀ x, Layer (S x).D}
    (hp : Tape enc (fun x => (S x).pins) p)
    (hc : Tape enc (fun x => (S x).cursor) c)
    (hv : Tape enc (fun x => (S x).layer) v) :
    Tape enc (fun x => (S x).cursor) (fun x => step (t x) (p x) (c x) (v x)) := by
  have z := hc.fst.bindOption (b := fun x => (S x).tracker)
    (f := fun x i => (v x).2[i]?) (fun r _ hr hi => (hv.snd.read r hr).atOpt hi)
  apply z.splitOption
  · intro Y code r hr he
    exact ((Tape.none _ (fun _ => unary)).of_pair (hc.snd.read r hr)).cong
      (fun y => by simp [Traceback.step,he])
  · intro Y code r l hr hl he
    have a : Checkable enc S (fun x => Learning.pinCheck (t x) (p x) (v x).1) := f.pinCheck h hp hv.fst
    have j : Checkable code (fun y => S (r y))
        (fun y => Learning.pinCheck (t (r y)) (p (r y)) (v (r y)).1) := a.read r hr
    exact (j.jump (h.read _ hr) hl (hc.snd.read _ hr)).cong
      (fun y => by simp [Traceback.step,he])

end Holant.Oracle
