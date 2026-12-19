import Holant.MachineFlatMap

/-! Search and tests over polynomially many encoded records. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open Encoding

variable {X : Type} {enc : X → Word}
variable {A : X → Type} {a : ∀ x, A x → Word} {l : ∀ x, List (A x)} {v : ∀ x, A x}
variable (h : Tape enc (fun x => array (a x)) l)
include h

theorem head : Tape enc (fun x => opt (a x)) (fun x => (l x).head?) := by
  apply Tape.cases _ h.count.zero
  · exact (none _ _).cong (fun y => by
      rw [List.eq_nil_of_length_eq_zero y.property]; rfl)
  · let r := fun y : {x // ¬ (l x).length = 0} => y.val
    have e := (h.read r (.identity _)).getElem (.const _ 0) (fun y => Nat.pos_of_ne_zero y.property)
    exact e.some.cong (fun y => by simp [List.head?_eq_getElem?,r,
      List.getElem?_eq_getElem (Nat.pos_of_ne_zero y.property)])

variable {p : ∀ x, A x → Bool}
variable (hp : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tests code (fun y => p (r y) (t y)))

include hp in
theorem find : Tape enc (fun x => opt (a x)) (fun x => (l x).find? (p x)) := by
  apply (h.filter hp).head.cong
  intro x
  induction l x with
  | nil => rfl
  | cons v s ih => cases t : p x v <;> simp [t,ih]

include hp in
theorem any : Tests enc (fun x => (l x).any (p x)) := by
  apply (h.find hp).isSome.cong
  intro x
  induction l x with
  | nil => rfl
  | cons v s ih => cases t : p x v <;> simp [t,ih]

include hp in
theorem all : Tests enc (fun x => (l x).all (p x)) := by
  apply ((h.any (p := fun x t => !(p x t))
    (fun r t hr ht => (hp r t hr ht).map Bool.not)).map Bool.not).cong
  intro x
  induction l x with
  | nil => rfl
  | cons v s ih => cases t : p x v <;> simp [t,ih]

theorem mem (hv : Tape enc a v) (inj : ∀ x, Function.Injective (a x)) :
    Tests enc (fun x => v x ∈ l x) := by
  classical
  apply ((h.any (p := fun x t => decide (t = v x))
    (fun r _ hr ht => (ht.eq (hv.read r hr) (fun y => inj (r y))).map
      (fun t => decide t))).map (· = true)).iff
  intro x
  simp

theorem forall_mem {f : ∀ x, A x → Prop}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tests code (fun y => f (r y) (t y))) :
    Tests enc (fun x => ∀ v ∈ l x, f x v) := by
  classical
  apply ((h.all (p := fun x t => decide (f x t))
    (fun r t hr ht => (hf r t hr ht).map (fun v => decide v))).map (· = true)).iff
  intro x
  simp

end Holant.Oracle.Tape
