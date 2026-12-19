import Holant.MachineSearch

/-! A family of constraints is accessed by its unary ordinal. The
width-descent recursion is instantiated a fixed number of times. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions ClassicalSum

variable {X Y : Type} {enc : X → Word} {code : Y → Word} {S : X → Schema}
variable {E : X → Type} {e : ∀ x, E x → Word} {d : ℕ} {n : X → ℕ}

def Family (enc : X → Word) (S : X → Schema) {E : X → Type} (e : ∀ x, E x → Word) {n : X → ℕ}
    (Q : ∀ x, Fin (n x) → Learning.Oracle (E x) (S x).D) : Prop :=
  ∀ {Y : Type} {code : Y → Word} (r : Y → X) (i : ∀ y, Fin (n (r y))),
    Computes code (fun y => enc (r y)) → Counts code (fun y => (i y).val) →
    Callable code (fun y => S (r y)) (fun y => e (r y)) (fun y => Q (r y) (i y))

def Programmable (L : Learning.Solver) : Prop :=
  ∀ {X : Type} {enc : X → Word} {S : X → Schema} {E : X → Type}
    {e : ∀ x, E x → Word} {d : ℕ} {n : X → ℕ}
    (Q : ∀ x, Fin (n x+1) → Learning.Oracle (E x) (S x).D),
    Catalogued enc S d → Counts enc n → Family enc S e Q →
    Callable enc S e (fun x => L (S x).L (Q x))

variable {Q : ∀ x, Fin (n x) → Learning.Oracle (E x) (S x).D}

theorem Family.read (g : Family enc S e Q)
    (r : Y → X) (hr : Computes code (fun y => enc (r y))) :
    Family code (fun y => S (r y)) (fun y => e (r y)) (fun y => Q (r y)) :=
  fun t i ht hi => g (r ∘ t) i (hr.read _ ht) hi

theorem Family.single (g : Family enc S e Q) {i : ∀ x, Fin (n x)}
    (hi : Counts enc (fun x => (i x).val)) :
    Callable enc S e (fun x => Q x (i x)) := g id i (.identity _) hi

theorem Family.tests (g : Family enc S e Q) (hn : Counts enc n) :
    Checkable enc S (fun x => Learning.tests (Q x)) := by
  intro Y code r v hr hv
  apply (Tape.range (hn.read r hr)).all
  intro Z base t i ht hi
  exact (g (r ∘ t) i (hr.read t ht) hi).test id _ (.identity _) (hv.read t ht)

theorem Programmable.base : Programmable Learning.base := by
  intro X enc S E e d n Q _ hn g
  have t : Checkable enc S (fun x => Learning.tests (Q x)) := Family.tests g (hn.add (.const _ 1))
  constructor
  · exact t
  · intro Y code r p hr hp
    apply ((g r (fun _ => 0) hr (.const _ 0)).ask id p (.identity _) hp).bind
    intro Z base q v hq hv
    apply Tape.ok
    apply hv.filterOption
    exact fun u w hu hw => t (r ∘ q ∘ u) w ((hr.read q hq).read _ hu) hw

end Holant.Oracle
