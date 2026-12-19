import Holant.MachineHistory

/-! Encodings and lookup on cached direction classes. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum Evaluating

namespace Schema
variable {K : Type} (S : Schema) (b : K → Word)
abbrev item (i : S.I) := Tape.pair S.cert (Tape.opt (Tape.pair (S.letter i) b))
abbrev data (i : S.I) := Tape.array (S.item b i)
def instr (w : Evaluating.Instruction S.D K) := push (S.name w.1) (S.data b w.1 w.2)
abbrev hist := Tape.array (S.instr b)
abbrev reg := Tape.pair (S.hist b) S.cert
abbrev pos := Tape.opt (Tape.pair S.row b)
end Schema

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {K : X → Type} {e : Index K}
variable {i : ∀ x, (S x).I} {u : ∀ x, Row (S x).D} {q : ∀ x, Search (S x).D}
variable {v : ∀ x, TableAt (S x).D (K x) (i x)}
variable {w : ∀ x, Evaluating.Instruction (S x).D (K x)}

namespace Tape
theorem sortName (hw : Tape enc (fun x => (S x).instr (e.scalar x)) w) :
    Tape enc (fun x => (S x).name) (fun x => (w x).1) := hw.build.fst

theorem records (hw : Tape enc (fun x => (S x).instr (e.scalar x)) w) :
    Tape enc (fun x => (S x).data (e.scalar x) (w x).1) (fun x => (w x).2) := hw.build.snd

theorem instr (hi : Tape enc (fun x => (S x).name) i)
    (hv : Tape enc (fun x => (S x).data (e.scalar x) (i x)) v) :
    Tape enc (fun x => (S x).instr (e.scalar x)) (fun x => ⟨i x,v x⟩) :=
  hi.build.field hv.build

end Tape

namespace Entries
variable [∀ x, Field (K x)] [∀ x, DecidableEq (K x)] [∀ x, Fintype (K x)]
variable {f : ∀ x, Row (S x).D → K x}
variable (a : Entries enc S e f) (g : Catalogued enc S d) (b : e.RingOps false (fun _ => True) enc)
variable (hi : Tape enc (fun x => (S x).name) i) (h : Searchable enc S q)
include a g b hi h

theorem classQuery (hu : Tape enc (fun x => (S x).row) u) :
    Searchable enc S (fun x => ClassicalSum.classQuery (S x).L.order (S x).L.values
      ((S x).L.values (i x)) (q x) (rows (i x) (f x)) (u x)) := by
  let p := a.palette g b hi
  apply h.select g p
  intro Y code r v hr hv
  exact (p.same r _ _ hr hv (hu.read r hr)).decide

theorem unionQuery :
    Searchable enc S (fun x => ClassicalSum.unionQuery (S x).L.order (S x).L.values
      ((S x).L.values (i x)) (q x) (rows (i x) (f x))) := by
  apply h.select g (a.palette g b hi)
  intro Y code r v hr hv
  exact ((a.read r hr).advice (g.read _ hr) (b.read _ hr) (hi.read _ hr) hv).isSome

theorem items (m : ℕ) :
    Tape enc (fun x => (S x).data (e.scalar x) (i x))
      (fun x => Cache.items (S x).L m (i x) (q x) (rows (i x) (f x))) := by
  apply (h.sweep g (a.palette g b hi)).map
  intro Y code r v hr hv
  have z := g.read r hr
  have l := a.read r hr
  have j := hi.read r hr
  have k := b.read r hr
  have hq : Searchable code (fun y => S (r y)) (fun y => q (r y)) := h.read r hr
  have c : Searchable code (fun y => S (r y)) (fun y =>
      ClassicalSum.classQuery (S (r y)).L.order (S (r y)).L.values
        ((S (r y)).L.values (i (r y))) (q (r y)) (rows (i (r y)) (f (r y))) (v y)) :=
    l.classQuery z k j (q := fun y => q (r y)) @hq hv
  exact (c.compile z m).of_pair (l.advice z k j hv)

end Entries

namespace Catalogued
variable (g : Catalogued enc S d)
include g

theorem pickData
    (hv : Tape enc (fun x => (S x).data (e.scalar x) (i x)) v)
    (hu : Tape enc (fun x => (S x).row) u) :
    Tape enc (fun x => Tape.opt (Tape.pair ((S x).letter (i x)) (e.scalar x)))
      (fun x => ClassicalSum.pick (Cache.tests (S x).L (v x)) (u x)) := by
  have z := hv.find (p := fun x y => membership (Learning.offline (S x).L y.1) (u x))
    (by
      intro Y code r y hr hy
      have b := g.read r hr
      have h : Tape code (fun u => (S (r u)).pins) (fun j => fullPins (u (r j))) :=
        b.pins (fun q _ hq ht => ((b.read q hq).cell (hu.read _ (hr.read _ hq)) ht).some)
      exact (b.offline hy.fst h).isSome)
  have k := z.bindOption (b := fun x => Tape.pair ((S x).letter (i x)) (e.scalar x))
    (f := fun _ => Prod.snd) (fun _ _ _ hy => hy.snd)
  apply k.cong
  intro x
  unfold ClassicalSum.pick Cache.tests
  rw [List.find?_map]
  simp only [Function.comp_def]
  cases (v x).find? (fun a => membership (Learning.offline (S x).L a.1) (u x)) <;> rfl

end Catalogued
end Holant.Oracle
