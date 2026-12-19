import Holant.MachineRegisterFibre

/-! Random access to a classical fibre, including both directions
of the matching between pure incidences and physical wire ends. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle Tour ClassicalSum.Cycle Channel.Filtration.Rigid
attribute [local instance] portFinite portDecidable
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Fibre (K x)} {d w : ℕ}


def leftOrder {K : Type} [Field K] (B : Fibre K) (i : Fin B.reg.v) (j : Fin (B.m i)) :
    B.A i j ≃ Fin (B.w (B.ports (⟨i,j⟩,false)).1) := Equiv.refl _

def rightOrder {K : Type} [Field K] (B : Fibre K) (i : Fin B.reg.v) (j : Fin (B.m i)) :
    B.H i j ≃ Fin (B.w (B.ports (⟨i,j⟩,true)).1) := Equiv.refl _

structure Bounded {K : Type} [Field K] (B : Fibre K) (d w : ℕ) : Prop where
  width : ∀ i, Fintype.card (B.reg.D i) ≤ d
  short : ∀ i, B.reg.r i ≤ w
  small : ∀ i, B.w i ≤ d
  few : ∀ i, B.m i ≤ w

structure Access (enc : X → Word) (e : Index K) (R : ∀ x, Fibre (K x)) : Prop where
  wires : Counts enc (fun x => (R x).reg.n)
  gates : Counts enc (fun x => (R x).reg.v)
  width : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.n),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => Fintype.card ((R (t y)).reg.D (i y)))
  arity : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (R (t y)).reg.r (i y))
  endAt : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (j : ∀ y, Fin ((R (t y)).reg.r (i y))),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (j y).val) →
    Counts code (fun y => ((R (t y)).reg.p ⟨i y,j y⟩).1.val) ∧
    Known false (fun _ => True) code (fun y => ((R (t y)).reg.p ⟨i y,j y⟩).2)
  length : Counts enc (fun x => (R x).n)
  spins : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).n),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (R (t y)).w (i y))
  pairs : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Counts code (fun y => (R (t y)).m (i y))
  source : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (a : ∀ y, (R (t y)).Order)
    (b : Y → Bool), Computes code (fun y => enc (t y)) →
    Counts code (fun y => (a y).1.val) → Counts code (fun y => (a y).2.val) → Tests code b →
    Counts code (fun y => ((R (t y)).ports (a y,b y)).1.val) ∧
    Tests code (fun y => ((R (t y)).ports (a y,b y)).2)
  target : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (s : ∀ y, Tour.End (R (t y)).n),
    Computes code (fun y => enc (t y)) →
    Counts code (fun y => (s y).1.val) → Tests code (fun y => (s y).2) →
    Counts code (fun y => ((R (t y)).ports.symm (s y)).1.1.val) ∧
    Counts code (fun y => ((R (t y)).ports.symm (s y)).1.2.val) ∧
    Tests code (fun y => ((R (t y)).ports.symm (s y)).2)
  data : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (z : ∀ y, (R (t y)).Key (i y)),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Positions code (fun y => Source.order (R (t y)).reg (i y)) (fun y => (z y).1) →
    Positions code (fun y => (R (t y)).leftOrder (i y)) (fun y => (z y).2.1) →
    Positions code (fun y => (R (t y)).rightOrder (i y)) (fun y => (z y).2.2) →
    (e.pull t).Item false (fun _ => True) code
      (fun y => Pieces.head ((R (t y)).data (i y)) (z y))

structure Located (enc : X → Word) (R : ∀ x, Fibre (K x))
    (z : ∀ x, (R x).Marks) : Prop where
  positions : ∀ {Y : Type} {code : Y → Word} (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v),
    Computes code (fun y => enc (t y)) → Counts code (fun y => (i y).val) →
    Positions code (fun y => Source.order (R (t y)).reg (i y)) (fun y => (z (t y) (i y)).1) ∧
    Positions code (fun y => (R (t y)).leftOrder (i y)) (fun y => (z (t y) (i y)).2.1) ∧
    Positions code (fun y => (R (t y)).rightOrder (i y)) (fun y => (z (t y) (i y)).2.2)

namespace Access
variable (h : Access enc e R) (b : ∀ x, (R x).Bounded d w)

include h b in
theorem slots (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val)) :
    ShapeRead code w d (n := fun y => (R (t y)).reg.r (i y))
      (fun y j => Fintype.card (Port (R (t y)).reg.p (R (t y)).reg.D (i y) j)) where
  arity := h.arity t i ht hi
  short _ := (b _).short _
  bound _ _ := (b _).width _
  value := by
    intro Z src q j hq hj
    have g := h.endAt (t ∘ q) (fun s => i (q s)) j (ht.read _ hq) (hi.read _ hq) hj
    exact h.width (t ∘ q) (fun z => ((R (t (q z))).reg.p ⟨i (q z),j z⟩).1) (ht.read q hq) g.1

include h b in
theorem angles (t : Y → X) (i : ∀ y, Fin (R (t y)).reg.v)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).val))
    (bit : Bool) :
    ShapeRead code w d (n := fun y => (R (t y)).m (i y))
      (fun y j => (R (t y)).w ((R (t y)).ports (⟨i y,j⟩,bit)).1) where
  arity := h.pairs t i ht hi
  short _ := (b _).few _
  bound _ _ := (b _).small _
  value := by
    intro Z src q j hq hj
    have g := h.source (t ∘ q) (fun s => ⟨i (q s),j s⟩) (fun _ => bit)
      (ht.read _ hq) (hi.read _ hq) hj (.const _ bit)
    exact h.spins (t ∘ q) (fun z => ((R (t (q z))).ports (⟨i (q z),j z⟩,bit)).1)
      (ht.read q hq) g.1

include h in
theorem load {z : ∀ x, (R x).Marks} (a : Located enc R z) :
    Source.Access enc e (fun x => (R x).load (z x)) where
  wires := h.wires
  gates := h.gates
  width := h.width
  arity := h.arity
  endAt := h.endAt
  scalar t i ht hi := by
    obtain ⟨g,l,r⟩ := a.positions t i ht hi
    exact h.data t i (fun y => z (t y) (i y)) ht hi g l r
  ket t i u ht hi hu := by
    obtain ⟨_,l,r⟩ := a.positions t i ht hi
    exact h.data t i (fun y => (u y,(z (t y) (i y)).2)) ht hi hu l r

end Access
end Holant.Quadratic.Mixed.WeylNetwork.Fibre
