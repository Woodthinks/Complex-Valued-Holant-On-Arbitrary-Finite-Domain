import Holant.MachineFuseReach
import Holant.MachineElement
import Holant.MachineTraverse

/-!
# Compiling propagation on a variable set of vertices

The stack holds a single table of bits from the previous round.
All neighbor tests are made by indexed lookup and bounded search.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Propagation
open scoped Classical

variable {X : Type} {enc : X → Word} {V : X → Type} {e : Index V}
  {seed : ∀ x, V x → Prop} {step : ∀ x, V x → V x → Prop}

structure Program (enc : X → Word) (e : Index V) (seed : ∀ x, V x → Prop)
    (step : ∀ x, V x → V x → Prop) : Prop where
  count : Counts enc e.length
  start : Tests (e.inspect enc) (fun p => seed p.1 p.2)
  test : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i j : ∀ y, V (t y)),
    Computes code (fun y => enc (t y)) → (e.pull t).Item false (fun _ => True) code i →
    (e.pull t).Item false (fun _ => True) code j → Tests code (fun y => step (t y) (i y) (j y))

def marks (e : Index V) (x : X) (f : V x → Prop) :=
  e.table x (fun v => Tape.bit (decide (f v)))

theorem check {f : ∀ x, V x → Prop} {v : ∀ x, V x}
    (h : Tape enc (marks e) f) (hv : e.Item false (fun _ => True) enc v) :
    Tests enc (fun x => f x (v x)) := by
  have g : Tape enc (fun _ => Tape.bit) (fun x => decide (f x (v x))) :=
    e.lookup (f := fun x a => Tape.bit (decide (f x a))) h hv
  exact (g.bool.map (· = true)).iff (fun _ => by simp)

theorem table {f : ∀ x, V x → Prop}
    (n : Counts enc e.length) (h : Tests (e.inspect enc) (fun p => f p.1 p.2)) :
    Tape enc (marks e) f :=
  e.tabulate (f := fun x a => Tape.bit (decide (f x a))) n (Tape.of_bool h.decide)

variable (g : Program enc e seed step)

include g in
theorem Program.rounds {n : X → ℕ} (hn : Counts enc n) :
    Tape enc (marks e) (fun x => reached (seed x) (step x) (n x)) := by
  refine Tape.scan (fun x k => reached (seed x) (step x) k) hn
    (table (f := seed) g.count g.start) ?_
    (g.count.size.mul (PolyCost.const _ (2*1+1))) ?_
  · intro Y code r k _ hr _ prev
    let t := e.pull r
    let F := fun y => reached (seed (r y)) (step (r y)) (k y)
    have h0 : Tape code (marks t) F := prev
    have ht : Counts code t.length := g.count.read r hr
    have he : Computes (t.inspect code) (fun z => code z.1) := t.origin
    have hi := t.element (enc := code) (ε := false) (ok := fun _ => True)
    apply table (e := t) ht
    have a := check (e := t.pull Sigma.fst) (h0.read Sigma.fst he) hi
    let u := t.pull (Sigma.fst (β := fun y => V (r y)))
    let q := u.inspect (t.inspect code)
    have hq : Computes q (fun z => t.inspect code z.1) := u.origin
    have hb := check (e := u.pull Sigma.fst)
      ((h0.read Sigma.fst he).read Sigma.fst hq) u.element
    have hc := g.test (code := q) (fun z => r z.1.1) (fun z => z.2) (fun z => z.1.2)
      ((hr.read Sigma.fst he).read Sigma.fst hq) u.element (hi.read Sigma.fst hq)
    have hd := u.any (p := fun z i => F z.1 i ∧ step (r z.1) i z.2)
      (ht.read Sigma.fst he) (hb.and hc)
    exact (a.or hd).iff (fun z => by rw [reached])
  intro x _ _
  exact vector_size _ (fun _ => le_rfl)

include g in
theorem Program.solve [∀ x, Fintype (V x)] {v : ∀ x, V x}
    (hv : e.Item false (fun _ => True) enc v) :
    Tests enc (fun x => closure (seed x) (step x) (v x)) := by
  have n : Counts enc (fun x => Fintype.card (V x)) :=
    g.count.cong fun x => ((Fintype.card_congr (e.slot x)).trans (Fintype.card_fin _)).symm
  exact check (e := e) (g.rounds n) hv

end Holant.Oracle.Propagation
