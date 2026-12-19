import Holant.MachineLoops

/-! Dense renumbering of a decidable subset, with polynomial-time maps
both to and from its ambient numbering. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Index
open scoped Classical

variable {X Y : Type} {A : X → Type} {ε : Bool} {ok : Answer → Prop}
variable {enc : X → Word} {code : Y → Word}
variable (e : Index A) (p : ∀ x, A x → Prop)

def tag (x : X) (i : Fin (e.length x)) : Bool := decide (p x ((e.slot x).symm i))

def toKept (x : X) : {a : A x // p x a} ≃ Orbit.Kept (e.tag p x) :=
  (e.slot x).subtypeEquiv (fun a => by simp [tag])

def filter : Index (fun x => {a : A x // p x a}) :=
  ⟨fun x => Orbit.size (e.tag p x),fun x => (e.toKept p x).trans (Orbit.index (e.tag p x))⟩

variable (h : e.Clock ε ok enc)
variable (hp : Known ε ok (e.inspect enc) (fun y => p y.1 y.2))

include hp in
theorem tag_known : Known ε ok (atIndex enc e.length) (fun y => e.tag p y.1 y.2) :=
  (hp.read (fun y : Range e.length => ⟨y.1,(e.slot y.1).symm y.2⟩) e.input).map (fun q => decide q)

include h hp

theorem filter_clock : (e.filter p).Clock ε ok enc :=
  Orbit.size_program (p := e.tag p) h (e.tag_known p hp)

theorem filter_item (a : Y → X) (ha : Builds ε ok code (fun y => enc (a y)))
    (v : ∀ y, {u : A (a y) // p (a y) u}) :
    ((e.filter p).pull a).Item ε ok code v ↔
      (e.pull a).Item ε ok code (fun y => (v y).val) := by
  constructor
  · intro hv
    apply (Orbit.select_program (p := e.tag p) h (e.tag_known p hp) a
      (fun y => (e.filter p).slot (a y) (v y)) ha hv).cong
    intro y
    exact congrArg (fun w : Orbit.Kept (e.tag p (a y)) => w.val.val)
      (Equiv.symm_apply_apply (Orbit.index _) (e.toKept p (a y) (v y)))
  · intro hv
    exact Orbit.rank_program (p := e.tag p) h (e.tag_known p hp) a
      (fun y => e.slot (a y) (v y).val) ha hv

end Holant.Oracle.Index
