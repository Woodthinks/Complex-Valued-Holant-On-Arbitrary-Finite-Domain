import Holant.MachineRegisterFibreRead

/-! A pure transition entry requires one field inversion and a
single perturbation of the two pure incidences at the anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle Tour ClassicalSum.Cycle Channel.Filtration.Rigid
attribute [local instance] portFinite portDecidable
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Fibre (K x)} {d w : ℕ}


theorem write {n : X → ℕ} {m : ∀ x, Fin (n x) → ℕ}
    {A : ∀ x, Fin (n x) → Type} {a : ∀ x i, A x i ≃ Fin (m x i)}
    {z : ∀ x i, A x i} {i : ∀ x, Fin (n x)} {u : ∀ x, A x (i x)}
    (l : Positions enc a z) (hi : Counts enc (fun x => (i x).val))
    (hu : Counts enc (fun x => (a x (i x) (u x)).val)) :
    Positions enc a (fun x => Function.update (z x) (i x) (u x)) := by
  intro Z src t j ht hj
  have g := hj.eq (hi.read t ht)
  refine (g.choose (hu.read t ht) (l t j ht hj)).cong ?_
  intro y
  by_cases q : j y = i (t y)
  · rw [ite_eq_left (congrArg Fin.val q)]
    symm
    exact (congrArg (fun r => (a (t y) r (Function.update (z (t y)) (i (t y))
      (u (t y)) r)).val) q).trans
      (congrArg (fun v => (a (t y) (i (t y)) v).val) (Function.update_self _ _ _))
  simp [q,← Fin.ext_iff]

namespace Access
variable (h : Access enc e R) {z : ∀ x, (R x).Marks} (a : Located enc R z)
  (ops : e.RingOps false (fun _ => True) enc)

include h a ops in
theorem matrix (t : Y → X) (i : ∀ y, (R (t y)).Order)
    (u : ∀ y, (R (t y)).left (i y)) (v : ∀ y, (R (t y)).right (i y))
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).1.val))
    (hj : Counts code (fun y => (i y).2.val)) (hu : Counts code (fun y => (u y).val))
    (hv : Counts code (fun y => (v y).val)) :
    (e.pull t).Item false (fun _ => True) code
      (fun y => (R (t y)).matrices (z (t y)) (i y) (v y) (u y)) := by
  let q := fun y => (i y).1
  let r := fun y => (i y).2
  let f := fun y => z (t y) (q y)
  obtain ⟨g,l,s⟩ := a.positions t q ht hi
  have m := h.data t q f ht hi g l s
  have w := h.data t q (fun y => ((f y).1,Function.update (f y).2.1 (r y) (u y),
    Function.update (f y).2.2 (r y) (v y))) ht hi g
    (write (u := u) (i := r) l hj hu) (write (u := v) (i := r) s hj hv)
  exact (ops.read t ht).mul ((ops.read t ht).inv m) w

include h a ops in
theorem raw (t : Y → X) (i : ∀ y, (R (t y)).Order) (u v : Y → ℕ)
    (ht : Computes code (fun y => enc (t y))) (hi : Counts code (fun y => (i y).1.val))
    (hj : Counts code (fun y => (i y).2.val)) (hu : Counts code u) (hv : Counts code v) :
    (e.pull t).Item false (fun _ => True) code (fun y =>
      (R (t y)).circle.raw ((R (t y)).matrices (z (t y))) (i y) (u y) (v y)) := by
  let m := fun y => (R (t y)).w ((R (t y)).ports (i y,false)).1
  let n := fun y => (R (t y)).w ((R (t y)).ports (i y,true)).1
  have l : Counts code m := h.spins t (fun y => ((R (t y)).ports (i y,false)).1)
    ht (h.source t i (fun _ => false) ht hi hj (.const _ false)).1
  have r : Counts code n := h.spins t (fun y => ((R (t y)).ports (i y,true)).1)
    ht (h.source t i (fun _ => true) ht hi hj (.const _ true)).1
  let ok := fun y => u y < m y ∧ v y < n y
  apply Index.Item.cases ok ((hu.lt l).and (hv.lt r))
  · let T := {y // ok y}
    let q := fun y : T => y.val
    apply (h.matrix a ops (t ∘ q) (fun y => i (q y))
      (fun y => ⟨u (q y),y.property.1⟩) (fun y => ⟨v (q y),y.property.2⟩)
      (ht.pullback q) (hi.pullback q) (hj.pullback q) (hu.pullback q) (hv.pullback q)).cong
    intro y
    rw [Circle.raw]
    split
    · split
      · rfl
      next bad => exact False.elim (bad y.property.2)
    next bad => exact False.elim (bad y.property.1)
  · apply ((ops.zero.read t ht).read Subtype.val (.identity _)).cong
    intro y
    rw [Circle.raw]
    split
    · next g =>
      split
      · next k => exact False.elim (y.property ⟨g,k⟩)
      rfl
    rfl

include h a ops in
theorem pure : LocalPairs enc e (fun x => (R x).circle.pairing)
    (fun x => (R x).w) (fun x => (R x).circle.arc ((R x).matrices (z x))) where
  length := h.length
  spins := h.spins
  mate t s ht hi hb := by
    obtain ⟨f,q,v⟩ := h.target t s ht hi hb
    exact h.source t (fun y => ((R (t y)).ports.symm (s y)).1)
      (fun y => !((R (t y)).ports.symm (s y)).2) ht f q (v.map Bool.not)
  entry t s u v ht hi hb hu hv _ _ := by
    obtain ⟨f,q,g⟩ := h.target t s ht hi hb
    let i := fun y => ((R (t y)).ports.symm (s y)).1
    exact Index.Item.choose (g.map (· = true))
      (h.raw a ops t i v u ht f q hv hu) (h.raw a ops t i u v ht f q hu hv)

end Access
end Holant.Quadratic.Mixed.WeylNetwork.Fibre
