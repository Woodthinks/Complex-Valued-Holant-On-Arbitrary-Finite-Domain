import Holant.MachineRelayLift
import Holant.MachineMatSeek

/-!
# Reading the reachable labels in the product graph

The matrix size is fixed. The field, slot set and set of active labels
may change with the input.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Holant.Oracle.Propagation
open Chart
open scoped Classical

variable {X : Type} {enc : X → Word} {V K : X → Type} {e : Index V} {r : Index K}
  {seed : ∀ x, V x → Prop} {step : ∀ x, V x → V x → Prop}

theorem Program.read (g : Program enc e seed step) {Y : Type} {code : Y → Word}
    (t : Y → X) (ht : Computes code (fun y => enc (t y))) :
    Program code (e.pull t) (fun y => seed (t y)) (fun y => step (t y)) where
  count := g.count.read t ht
  start := g.start.read (fun p : Σ y, V (t y) => ⟨t p.1,p.2⟩)
    (e.call (code := (e.pull t).inspect code) (a := fun p => t p.1) (v := fun p => p.2) (ht.read Sigma.fst (e.pull t).origin) (e.pull t).element)
  test := fun a i j ha => g.test (t ∘ a) i j (ht.read a ha)

variable {D : Type} [Fintype D] [∀ x, Field (K x)]
  {initial : ∀ x, V x × Matrix D D (K x) → Prop}
  {edge : ∀ x, V x × Matrix D D (K x) → V x × Matrix D D (K x) → Prop}

structure Search (enc : X → Word) (e : Index V) (r : Index K)
    (initial : ∀ x, V x × Matrix D D (K x) → Prop)
    (edge : ∀ x, V x × Matrix D D (K x) → V x × Matrix D D (K x) → Prop) : Prop where
  ring : r.RingOps false (fun _ => True) enc
  count : Counts enc e.length
  start : ∀ {Y : Type} {code : Y → Word} (t : Y → X)
    (i : ∀ y, V (t y)) (M : ∀ y, Matrix D D (K (t y))),
    Computes code (fun y => enc (t y)) → (e.pull t).Item false (fun _ => True) code i →
    MatRead code (r.pull t) M → Tests code (fun y => initial (t y) (i y,M y))
  test : ∀ {Y : Type} {code : Y → Word} (t : Y → X)
    (i j : ∀ y, V (t y)) (M N : ∀ y, Matrix D D (K (t y))),
    Computes code (fun y => enc (t y)) → (e.pull t).Item false (fun _ => True) code i →
    (e.pull t).Item false (fun _ => True) code j → MatRead code (r.pull t) M →
    MatRead code (r.pull t) N → Tests code (fun y => edge (t y) (i y,M y) (j y,N y))

variable (s : Search enc e r initial edge)

include s
theorem Search.program : Program enc (e.pair (MatRead.array D D r)) initial edge := by
  let d := MatRead.array D D r
  have hd : Counts enc d.length := Index.columns_clock s.ring.clock (D × D)
  refine ⟨s.count.mul hd,?_,?_⟩
  · let T := Σ x, V x × Matrix D D (K x)
    let t : T → X := Sigma.fst
    let i : ∀ a : T, V (t a) × Matrix D D (K (t a)) := Sigma.snd
    have h := (e.pair d).origin (enc := enc) (ε := false) (ok := fun _ => True)
    have hv := (Index.pair_item (e := e.pull t) (d := d.pull t)
      (hd.read t h) i).mp (e.pair d).element
    exact s.start t (fun p => p.2.1) (fun p => p.2.2) h hv.1
      ((MatRead.item (A := D) (B := D) (v := fun p => p.2.2) (s.ring.read t h)).mp hv.2)
  intro Y code t i j ht hi hj
  have p := (Index.pair_item (e := e.pull t) (d := d.pull t) (hd.read t ht) i).mp hi
  have q := (Index.pair_item (e := e.pull t) (d := d.pull t) (hd.read t ht) j).mp hj
  exact s.test t (fun z => (i z).1) (fun z => (j z).1) (fun z => (i z).2) (fun z => (j z).2) ht p.1 q.1 ((MatRead.item (s.ring.read _ ht)).mp p.2)
    ((MatRead.item (s.ring.read _ ht)).mp q.2)

variable [∀ x, Fintype (V x)] [∀ x, Fintype (K x)]
  {good : ∀ x, V x → Matrix D D (K x) → Prop}
  (l : ∀ x, Lift (seed x) (step x) (initial x) (edge x) (good x))

include l
theorem Search.label {Y : Type} {code : Y → Word}
    (t : Y → X) (i : ∀ y, V (t y)) (M : ∀ y, Matrix D D (K (t y)))
    (ht : Computes code (fun y => enc (t y))) (hi : (e.pull t).Item false (fun _ => True) code i)
    (hm : MatRead code (r.pull t) M) :
    Tests code (fun y => closure (seed (t y)) (step (t y)) (i y) ∧ good (t y) (i y) (M y)) := by
  have f := s.ring.read _ ht
  have h := (Index.pair_item (e := e.pull t) (d := MatRead.array D D (r.pull t))
    (Index.columns_clock f.clock (D × D)) (fun y => (i y,M y))).mpr
    ⟨hi,(MatRead.item f).mpr hm⟩
  exact ((s.program.read t ht).solve (v := fun y => (i y,M y)) h).iff
    fun y => (l (t y)).packet _ _

end Holant.Oracle.Propagation
