import Holant.MachineSearch

/-! Asking for fork witnesses subject to arbitrary agreements. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Encoding Transitions ClassicalSum

def Schema.witness (S : Schema) (u : Learning.Pair S.D) :=
  push (S.subset u.fixed) (push (S.row u.u) (S.row u.v))

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {A : ∀ x, Finset (S x).I} {i : ∀ x, (S x).I} {u : ∀ x, Row (S x).D}
variable {v : ∀ x, Learning.Pair (S x).D}

theorem Tape.fixed (h : Tape enc (fun x => (S x).witness) v) :
    Tape enc (fun x => (S x).subset) (fun x => (v x).fixed) := h.build.fst

theorem Tape.first (h : Tape enc (fun x => (S x).witness) v) :
    Tape enc (fun x => (S x).row) (fun x => (v x).u) := h.build.snd.fst

theorem Tape.second (h : Tape enc (fun x => (S x).witness) v) :
    Tape enc (fun x => (S x).row) (fun x => (v x).v) := h.build.snd.snd

namespace Catalogued
variable (g : Catalogued enc S d)
include g

theorem subset
    (h : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (j : ∀ y, (S (r y)).I),
      Computes code (fun y => enc (r y)) → Tape code (fun y => (S (r y)).name) j →
      Tests code (fun y => j y ∈ A (r y))) :
    Tape enc (fun x => (S x).subset) A :=
  g.tuple (A := fun _ _ => Bool) (a := fun _ _ => Tape.bit)
    (v := fun x i => decide (i ∈ A x))
    (fun r j hr hj => Tape.of_bool (h r j hr hj).decide)

theorem member (h : Tape enc (fun x => (S x).subset) A)
    (hi : Tape enc (fun x => (S x).name) i) :
    Tests enc (fun x => i x ∈ A x) := by
  have t := g.access (A := fun _ _ => Bool) (a := fun _ _ => Tape.bit)
    (v := fun x j => decide (j ∈ A x)) h hi
  exact (t.bool.map (· = true)).iff (fun _ => decide_eq_true_iff)

theorem insert (h : Tape enc (fun x => (S x).subset) A)
    (hi : Tape enc (fun x => (S x).name) i) :
    Tape enc (fun x => (S x).subset) (fun x => Insert.insert (i x) (A x)) := by
  apply g.subset
  intro Y code r j hr hj
  exact ((hj.eq (hi.read r hr) (fun y => (S (r y)).unique)).or
    ((g.read r hr).member (h.read _ hr) hj)).iff (fun _ => Finset.mem_insert.symm)

theorem before (hi : Tape enc (fun x => (S x).name) i) :
    Tape enc (fun x => (S x).subset) (fun x => Learning.before (S x).L.order (i x)) := by
  apply g.subset
  intro Y code r j hr hj
  apply (((g.read r hr).place hj).lt ((g.place hi).read r hr)).iff
  intro y
  simp [Learning.before]

theorem onSet (h : Tape enc (fun x => (S x).subset) A)
    (hu : Tape enc (fun x => (S x).row) u) :
    Tape enc (fun x => (S x).pins) (fun x => Learning.onSet (A x) (u x)) := by
  apply g.pins
  intro Y code r j hr hj
  have t := g.read r hr
  exact Tape.choose (t.member (h.read r hr) hj) (t.cell (hu.read _ hr) hj).some (.none _ _)

end Catalogued

theorem Callable.fork {E : X → Type} {e : ∀ x, E x → Word}
    {Q : ∀ x, Learning.Oracle (E x) (S x).D}
    (h : Callable enc S e Q) (g : Catalogued enc S d)
    {a b : ∀ x, (S x).D (i x)}
    (hA : Tape enc (fun x => (S x).subset) A) (hi : Tape enc (fun x => (S x).name) i)
    (ha : Tape enc (fun x => (S x).letter (i x)) a)
    (hb : Tape enc (fun x => (S x).letter (i x)) b) :
    Tape enc (fun x => Tape.err (e x) (Tape.opt (S x).witness))
      (fun x => Learning.agreePair (Q x) (A x) (i x) (a x) (b x)) := by
  unfold Learning.agreePair
  apply (h.ask id _ (.identity _) (g.onlyAt hi ha)).bind
  intro Y code r t hr ht
  apply ht.splitOption
  · intro Z src q _ hq
    exact ((Tape.none _ _).ok _).cong (fun y => by simp [hq])
  · intro Z src q w hq hw he
    have f := hr.read q hq
    have k := g.read (r ∘ q) f
    have p := k.prescribe (k.onSet (hA.read _ f) hw) (hi.read _ f) (hb.read _ f).some
    simp only [he]
    apply (h.ask (r ∘ q) _ f p).bind
    intro W input u v hu hv
    apply Tape.ok
    apply hv.mapOption
    intro V bytes s z hs hz
    have t' := hu.read s hs
    exact ((hA.read _ f).read (u ∘ s) t').build.field
      ((hw.read (u ∘ s) t').build.field hz.build)

end Holant.Oracle
