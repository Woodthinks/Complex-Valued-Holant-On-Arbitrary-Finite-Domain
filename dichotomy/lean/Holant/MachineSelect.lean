import Holant.MachineRingFold

/-!
# Uniform finite search

A recognizer on a polynomially enumerable carrier can be compiled
to the first accepted item in its dense numbering. The recognizer
may call nested bounded quantifiers over other carriers.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Index
variable {X Y : Type} {A : X → Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {code : Y → Word}
variable (e : Index A) (p : ∀ x, A x → Prop)

def firstGood (h : ∀ x, ∃ u, p x u) (x : X) : {u : A x // p x u} :=
  let a := (e.filter p).slot x
  a.symm ⟨0,by
    obtain ⟨u,g⟩ := h x
    exact Nat.zero_lt_of_lt (a ⟨u,g⟩).isLt⟩

theorem selectFirst (r : e.Clock ε ok enc)
    (test : Known ε ok (e.inspect enc) (fun z => p z.1 z.2))
    (h : ∀ x, ∃ u, p x u) :
    e.Item ε ok enc (fun x => (e.firstGood p h x).val) := by
  refine (e.filter_item p r test id (Builds.identity _) (e.firstGood p h)).mp ?_
  change Unary ε ok enc (fun x => ((e.filter p).slot x (e.firstGood p h x)).val)
  exact (Unary.const _ 0).cong (fun x => by simp [firstGood])

theorem witness (r : e.Clock ε ok enc)
    (test : Known ε ok (e.inspect enc) (fun z => p z.1 z.2))
    (h : ∀ x, ∃ u, p x u) :
    ∃ f : ∀ x, A x, e.Item ε ok enc f ∧ ∀ x, p x (f x) :=
  ⟨fun x => (e.firstGood p h x).val,e.selectFirst p r test h,fun x => (e.firstGood p h x).property⟩

theorem every (r : e.Clock ε ok enc)
    (test : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (u : ∀ y, A (a y)),
      Builds ε ok code (fun y => enc (a y)) → (e.pull a).Item ε ok code u →
      Known ε ok code (fun y => p (a y) (u y))) :
    Known ε ok enc (fun x => ∀ u, p x u) :=
  e.all r (test Sigma.fst Sigma.snd e.origin e.element)

theorem existsSome (r : e.Clock ε ok enc)
    (test : ∀ {Y : Type} {code : Y → Word} (a : Y → X) (u : ∀ y, A (a y)),
      Builds ε ok code (fun y => enc (a y)) → (e.pull a).Item ε ok code u →
      Known ε ok code (fun y => p (a y) (u y))) :
    Known ε ok enc (fun x => ∃ u, p x u) :=
  e.any r (test Sigma.fst Sigma.snd e.origin e.element)

end Holant.Oracle.Index
