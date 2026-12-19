import Holant.MachineTransitionSchedule
import Holant.MachineTransitionQuery
import Holant.MachineRouteProgram

/-!
# From local matrix tables to a prefix algorithm

The machine takes lists of admissible single-visit transfers and a
procedure choosing the actual transfer at a physical assignment.
All compatibility comparisons, products, quotient names and final
checks are compiled from these data.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open ClassicalSum.Cycle Routing

variable {X : Type} {enc : X → Word} {K : X → Type} [∀ x, Field (K x)] {e : Index K}
variable {b d w : ℕ}
variable {u v : ∀ x, Key b d (K x)}

theorem attach_read (g : e.RingOps false (fun _ => True) enc)
    (h : Keys enc e u) (k : Keys enc e v) :
    Tape enc (fun x => Tape.opt (keyCode (e.scalar x))) (fun x => attach (u x) (v x)) := by
  have a := h.snd.fst.eq k.fst (fun _ => Tape.number_unique)
  have t := boxMul g (M := fun x => (u x).2.2) (N := fun x => (v x).2.2) h.snd.snd k.snd.snd
  exact Tape.choose a (h.fst.of_pair (k.snd.fst.of_pair t)).some (.none _ _)

theorem terminal_read [∀ x, DecidableEq (K x)] (g : e.RingOps false (fun _ => True) enc)
    (h : Keys enc e u) : Tests enc (fun x => terminal (u x)) := by
  have a := h.fst.eq h.snd.fst (fun _ => Tape.number_unique)
  exact (a.and (nonzero g (M := fun x => (u x).2.2) h.snd.snd)).decide

theorem options_read (g : e.RingOps false (fun _ => True) enc)
    {l : ∀ x, List (Key b d (K x))} (h : Keys enc e u)
    (k : Tape enc (fun x => Tape.array (keyCode (e.scalar x))) l) :
    Tape enc (fun x => Tape.array (keyCode (e.scalar x)))
      (fun x => (l x).filterMap (attach (u x))) := by
  apply k.filterMap (f := fun x => attach (u x))
  intro Y code r t hr ht
  have a : Keys code (e.pull r) (fun y => u (r y)) := h.read r hr
  have c : Keys code (e.pull r) t := ht
  have v := attach_read (b := b) (d := d) (K := fun y => K (r y)) (e := e.pull r)
    (u := fun y => u (r y)) (v := t) (g.read r hr) a c
  exact v

theorem action_read (g : e.RingOps false (fun _ => True) enc)
    {l : ∀ x, Option (Key b d (K x))} (h : Keys enc e u)
    (k : Tape enc (fun x => Tape.opt (keyCode (e.scalar x))) l) :
    Tape enc (fun x => Tape.opt (keyCode (e.scalar x)))
      (fun x => (l x).bind (attach (u x))) := by
  apply k.bindOption (f := fun x => attach (u x))
  intro Y code r t hr ht
  have a : Keys code (e.pull r) (fun y => u (r y)) := h.read r hr
  have c : Keys code (e.pull r) t := ht
  have v := attach_read (b := b) (d := d) (K := fun y => K (r y)) (e := e.pull r)
    (u := fun y => u (r y)) (v := t) (g.read r hr) a c
  exact v

structure Source (enc : X → Word) {U K : X → Type}
    (a : ∀ x, U x → Word) (e : Index K) (S : ∀ x, Schedule (U x) b d (K x)) : Prop where
  steps : Counts enc (fun x => (S x).steps)
  initial : Tape enc (fun x => Tape.array (keyCode (e.scalar x))) (fun x => (S x).initial)
  options : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (S (r y)).steps),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Tape code (fun y => Tape.array (keyCode (e.scalar (r y))))
      (fun y => (S (r y)).options (i y))
  enter : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (z : ∀ y, U (r y)),
    Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) z →
    Tape code (fun y => Tape.opt (keyCode (e.scalar (r y)))) (fun y => (S (r y)).enter (z y))
  action : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (S (r y)).steps)
    (z : ∀ y, U (r y)), Computes code (fun y => enc (r y)) →
    Counts code (fun y => (i y).val) → Tape code (fun y => a (r y)) z →
    Tape code (fun y => Tape.opt (keyCode (e.scalar (r y))))
      (fun y => (S (r y)).action (i y) (z y))

variable {U : X → Type} {a : ∀ x, U x → Word} {S : ∀ x, Schedule (U x) b d (K x)}
variable [∀ x, DecidableEq (K x)]

set_option maxHeartbeats 650000 in
theorem Source.compile (h : Source enc a e S) (g : e.RingOps false (fun _ => True) enc)
    (r : ∀ x i, ((S x).run.names i).length ≤ w) :
    Access enc a (fun x => (S x).run.test) w := by
  apply KeyAccess.access (P := fun x => (S x).run) (a := fun x => keyCode (e.scalar x))
  refine ⟨⟨fun x => key_inj (e.scalar_unique x),r,keyBound g,h.steps,h.initial,?_⟩,h.enter,?_,?_⟩
  · intro Y code f i v hf hi hv
    exact options_read (b := b) (d := d) (u := v) (l := fun j => (S (f j)).options (i j))
      (g.read f hf) hv (h.options f i hf hi)
  · intro Y code f i y v hf hi hy hv
    exact action_read (b := b) (d := d) (u := v) (l := fun j => (S (f j)).action (i j) (y j))
      (g.read f hf) hv (h.action f i y hf hi hy)
  · intro Y code f v hf hv
    exact terminal_read (b := b) (d := d) (u := v) (g.read f hf) hv

end Holant.Oracle.Transfer
