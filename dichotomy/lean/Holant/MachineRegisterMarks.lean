import Holant.MachineRegisterFibreRead

/-! Find one nonzero entry independently for every local tensor. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle Tour ClassicalSum.Cycle Channel.Filtration.Rigid
attribute [local instance] portFinite portDecidable
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Fibre (K x)} {d w : ℕ}


abbrev Jet (R : ∀ x, Fibre (K x)) := Σ x, Fin (R x).reg.v
abbrev gates (R : ∀ x, Fibre (K x)) := Index.ordinal (fun x => (R x).reg.v)

namespace Access
variable (h : Access enc e R) (b : ∀ x, (R x).Bounded d w)
open ShapeRead

def keys (R : ∀ x, Fibre (K x)) (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v) :
    Index (fun y => (R (t y)).Key (i y)) :=
  (cells (fun y => Source.order (R (t y)).reg (i y))).pair
    ((cells (fun y => (R (t y)).leftOrder (i y))).pair
      (cells (fun y => (R (t y)).rightOrder (i y))))

include h b in
theorem scan (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val)) :
    (keys R t i).Clock false (fun _ => True) code :=
  Index.pair_clock ((h.slots b t i ht hi).clock _)
    (Index.pair_clock ((h.angles b t i ht hi false).clock _)
      ((h.angles b t i ht hi true).clock _))

include h b in
theorem position (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val))
    {z : ∀ y, (R (t y)).Key (i y)} (hz : (keys R t i).Item false (fun _ => True) code z) :
    Positions code (fun y => Source.order (R (t y)).reg (i y)) (fun y => (z y).1) ∧
    Positions code (fun y => (R (t y)).leftOrder (i y)) (fun y => (z y).2.1) ∧
    Positions code (fun y => (R (t y)).rightOrder (i y)) (fun y => (z y).2.2) := by
  have g := h.slots b t i ht hi
  have l := h.angles b t i ht hi false
  have r := h.angles b t i ht hi true
  have cl := l.clock (fun y => (R (t y)).leftOrder (i y))
  have cr := r.clock (fun y => (R (t y)).rightOrder (i y))
  have ⟨u,v⟩ := (Index.pair_item (e := cells (fun y => Source.order (R (t y)).reg (i y)))
    (Index.pair_clock cl cr) z).mp hz
  have ⟨f,q⟩ := (Index.pair_item (e := cells (fun y => (R (t y)).leftOrder (i y)))
    cr (fun y => (z y).2)).mp v
  exact ⟨g.expose u,l.expose f,r.expose q⟩

include h b in
private theorem nonzero (ops : e.RingOps false (fun _ => True) enc)
    (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val))
    {z : ∀ y, (R (t y)).Key (i y)} (hz : (keys R t i).Item false (fun _ => True) code z) :
    Tests code (fun y => Pieces.head ((R (t y)).data (i y)) (z y) ≠ 0) := by
  obtain ⟨g,l,s⟩ := h.position b t i ht hi hz
  exact ((h.data t i z ht hi g l s).eq (ops.zero.read t ht)).not

include h b in
theorem occupied (ops : e.RingOps false (fun _ => True) enc)
    (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val)) :
    Tests code (fun y => ∃ z, Pieces.head ((R (t y)).data (i y)) z ≠ 0) := by
  apply (keys R t i).existsSome _ (h.scan b t i ht hi)
  intro Z src a z ha hz
  exact h.nonzero b ops (t ∘ a) (fun y => i (a y)) (ht.read a ha) (hi.read a ha) hz

include h b in
theorem active (ops : e.RingOps false (fun _ => True) enc) :
    Tests enc (fun x => ∀ i, ∃ z, Pieces.head ((R x).data i) z ≠ 0) := by
  let a := Fibre.gates R
  let t : Jet R → X := Sigma.fst
  let i : ∀ y : Jet R, Fin (R (t y)).reg.v := Sigma.snd
  have ht : Computes (a.inspect enc) (fun y => enc (t y)) := a.origin
  have hi : Counts (a.inspect enc) (fun y => (i y).val) := a.element
  exact a.all h.gates (h.occupied b ops t i ht hi)

include h b in
theorem marks (ops : e.RingOps false (fun _ => True) enc)
    (live : ∀ x i, ∃ z, Pieces.head ((R x).data i) z ≠ 0) :
    ∃ z, Located enc R z ∧ ∀ x, (R x).valid (z x) := by
  let a := Fibre.gates R
  let t : Jet R → X := Sigma.fst
  let i : ∀ y : Jet R, Fin (R (t y)).reg.v := Sigma.snd
  let k := keys R t i
  let p := fun y : Jet R => fun z => Pieces.head ((R (t y)).data (i y)) z ≠ 0
  have ht : Computes (a.inspect enc) (fun y => enc (t y)) := a.origin
  have hi : Counts (a.inspect enc) (fun y => (i y).val) := a.element
  have test : Known false (fun _ => True) (k.inspect (a.inspect enc))
      (fun y => p y.1 y.2) := by
    have hq := k.origin (enc := a.inspect enc) (ε := false) (ok := fun _ => True)
    exact h.nonzero b ops (t ∘ Sigma.fst) (fun y => i y.1) (ht.read _ hq) (hi.read _ hq) k.element
  obtain ⟨z,hz,ok⟩ := k.witness p (h.scan b t i ht hi) test fun y => live _ _
  refine ⟨fun x j => z ⟨x,j⟩,⟨?_⟩, fun x j => ok ⟨x,j⟩⟩
  intro Z src q j hq hj
  exact h.position b q j hq hj (z := fun y => z ⟨q y,j y⟩)
    (hz.read (fun y => ⟨q y,j y⟩) (a.call (a := q) (v := j) hq hj))

end Access

theorem value_zero_of_inactive {k : Type} [Field k] {B : Fibre k} (v : Fin B.reg.v)
    (h : ∀ z, Pieces.head (B.data v) z = 0) : B.value = 0 := by
  unfold value
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  apply Finset.prod_eq_zero (Finset.mem_univ v)
  exact h ⟨read B.reg.p x v,fun j => B.circle.input y ⟨v,j⟩,
    fun j => B.circle.output y ⟨v,j⟩⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre
