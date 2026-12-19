import Holant.MachineCylinder
import Holant.MachineCopies
import Holant.MachineBatch

/-! Computing admissible values for inactive table cells by the first
sample activating the cell. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions ClassicalSum

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {E : X → Type} {e : ∀ x, E x → Word} {n : X → ℕ}

theorem Tape.sample {s : ∀ x, Row (S x).D} {l : ∀ x, List (Row (S x).D)}
    (hs : Tape enc (fun x => (S x).row) s)
    (hl : Tape enc (fun x => array (S x).row) l) :
    Tape enc (fun x => sectionCode (S x).row (n := (l x).length+1))
      (fun x => Learning.sample (l x) (s x)) := by
  apply (hs.cons hl).cast
  intro x
  simp [sectionCode,Learning.sample,List.ofFn_succ]

theorem Catalogued.source (g : Catalogued enc S d) (hn : Counts enc n)
    {v : ∀ x, Fin (n x) → Row (S x).D}
    (hv : Tape enc (fun x => Tape.sectionCode (S x).row (n := n x)) v)
    {p : ∀ x, Sigma (S x).D} (hp : Tape enc (fun x => (S x).entries.name) p) :
    Tape enc (fun x => Tape.opt (Tape.number (n := n x))) (fun x => Learning.source (v x) (p x)) := by
  unfold Learning.source
  apply (Tape.range hn).find
  intro Y code r i hr hi
  have t := (hv.read r hr).sectionGet (i := i) hi
  exact (((g.read r hr).cell t (hp.base.read r hr)).eq (hp.arg.read r hr)
    (fun _ => Schema.distinct _ _)).decide

theorem Family.probe {Q : ∀ x, Fin (n x) → Learning.Oracle (E x) (S x).D}
    (h : Family enc S e Q) (g : Catalogued enc S d) (hn : Counts enc n)
    {v : ∀ x, Fin (n x) → Row (S x).D}
    (hv : Tape enc (fun x => Tape.sectionCode (S x).row (n := n x)) v)
    {p : ∀ x, Learning.Cell (S x).D} (hp : Tape enc (fun x => (S x).entries.entries.name) p) :
    Tape enc (fun x => Tape.err (e x) Tape.bit)
      (fun x => Learning.probeCell (v x) (Q x) (p x)) := by
  apply (g.source hn hv hp.base).splitOption
  · intro Y code r hr he
    have t := hp.arg.eq hp.base.arg (fun x => (S x).distinct (p x).1.1)
    simp only [Learning.probeCell,he]
    apply Tape.ok
    apply Tape.of_bool
    exact (t.read r hr).test (fun _ => by simp; exact Iff.rfl)
  · intro Y code r i hr hi he
    have j := hp.base.base.read r hr
    have a := hp.arg.read r hr
    have b := (h r i hr hi).ask id _ (.identity _) ((g.read r hr).onlyAt j a)
    simp only [Learning.probeCell,he]
    apply b.bind
    exact fun _ _ _ ht => (Tape.of_bool ht.isSome).ok _

theorem Family.enumerate {Q : ∀ x, Fin (n x) → Learning.Oracle (E x) (S x).D}
    (h : Family enc S e Q) (g : Catalogued enc S d) (hn : Counts enc n)
    {v : ∀ x, Fin (n x) → Row (S x).D}
    (hv : Tape enc (fun x => Tape.sectionCode (S x).row (n := n x)) v) :
    Tape enc (fun x => Tape.err (e x) (S x).menus) (fun x =>
      Learning.enumerate (S x).L (Learning.probeCell (v x) (Q x))) := by
  let f := fun x (p : Learning.Cell (S x).D) =>
    (Learning.probeCell (v x) (Q x) p).bind (fun b => Except.ok (if b then some p else none))
  have b := g.entries.entries.indices.batch (f := f) (e := e)
    (b := fun x => Tape.opt (S x).entries.entries.name) (by
      intro Y code r p hr hp
      unfold f
      apply (Family.probe (h.read r hr) (g.read r hr) (hn.read r hr) (hv.read r hr) hp).bind
      intro Z src q t hq ht
      exact (Tape.choose (ht.bool.map (· = true)) (hp.read q hq).some (.none _ _)).ok _)
  unfold Learning.enumerate
  apply b.bind
  intro Y code r t hr ht
  apply Tape.ok
  apply (g.read r hr).menus
  intro Z src q p hq hp
  have a := ((g.read r hr).read q hq).letters hp.base
  apply a.filter
  intro W input u v hu hv
  have c := ((hp.read u hu).entry hv).some
  exact ((ht.read (q ∘ u) (hq.read u hu)).mem c
    (fun y => Tape.opt_injective (S (r (q (u y)))).entries.entries.unique)).decide

end Holant.Oracle
