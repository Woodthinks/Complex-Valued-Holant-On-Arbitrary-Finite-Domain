import Holant.MachinePins

/-! Running, composing, and testing unary transition maps. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

theorem Known.decide {X : Type} {enc : X → Word} {ε : Bool} {ok : Answer → Prop}
    {p : X → Prop} [∀ x, Decidable (p x)] (h : Known ε ok enc p) :
    Known ε ok enc (fun x => Decidable.decide (p x)) := by
  classical
  apply (h.map (fun t => Decidable.decide t)).cong
  intro x
  by_cases b : p x <;> simp [b]

namespace Tape
variable {X : Type} {enc : X → Word} {S : X → Schema}
variable {i : ∀ x, (S x).I} {v : ∀ x, (S x).D (i x)} {p : ∀ x, Sigma (S x).D}
variable {k : ∀ x, Key (S x).D}

theorem entry (hi : Tape enc (fun x => (S x).name) i)
    (hv : Tape enc (fun x => (S x).letter (i x)) v) :
    Tape enc (fun x => (S x).entries.name) (fun x => ⟨i x,v x⟩) :=
  hi.build.field hv.build

theorem base (hp : Tape enc (fun x => (S x).entries.name) p) :
    Tape enc (fun x => (S x).name) (fun x => (p x).1) := hp.build.fst

theorem arg (hp : Tape enc (fun x => (S x).entries.name) p) :
    Tape enc (fun x => (S x).letter (p x).1) (fun x => (p x).2) := hp.build.snd

theorem index (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => (S x).name) (fun x => (k x).1) := hk.build.fst

theorem source (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => (S x).letter (k x).1) (fun x => (k x).2.1) := hk.build.snd.fst

theorem target (hk : Tape enc (fun x => (S x).key) k) :
    Tape enc (fun x => (S x).letter (k x).1) (fun x => (k x).2.2) := hk.build.snd.snd

end Tape

namespace Catalogued
variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ} (h : Catalogued enc S d)
variable {f g : ∀ x, Table (S x).D} {v : ∀ x, Row (S x).D}
include h

theorem identity : Tape enc (fun x => (S x).table) (fun x => Transitions.identity (S x).D) :=
  h.entries.row (fun _ _ _ hp => hp.arg)

theorem act (hf : Tape enc (fun x => (S x).table) f)
    (hv : Tape enc (fun x => (S x).row) v) :
    Tape enc (fun x => (S x).row) (fun x => Transitions.act (f x) (v x)) := by
  apply h.row
  intro Y code r i hr hi
  have t := h.read r hr
  exact t.entries.cell (hf.read r hr) (hi.entry (t.cell (hv.read _ hr) hi))

theorem compose (hf : Tape enc (fun x => (S x).table) f)
    (hg : Tape enc (fun x => (S x).table) g) :
    Tape enc (fun x => (S x).table) (fun x => Transitions.compose (f x) (g x)) := by
  apply h.entries.row
  intro Y code r p hr hp
  have t := (h.read r hr).entries
  have b := t.cell (v := fun y => g (r y)) (hg.read r hr) hp
  have j := hp.base.entry b
  exact t.cell (v := fun y => f (r y)) (hf.read r hr) j

theorem fixed {n : X → ℕ} (hn : Counts enc n) (hf : Tape enc (fun x => (S x).table) f) :
    Tests enc (fun x => FixedBefore (S x).L.order (n x) (f x)) := by
  apply h.all
  intro Y code r i hr hi
  have t := h.read r hr
  apply ((t.place hi).lt (hn.read _ hr)).imp
  apply t.allLetters hi
  intro Z input q v hq hv
  have b := t.read q hq
  have g := (hr.read q hq)
  exact (b.entries.cell (hf.read (r ∘ q) g) ((hi.read _ hq).entry hv)).eq hv
    (fun _ => Schema.distinct _ _)

end Catalogued
end Holant.Oracle
