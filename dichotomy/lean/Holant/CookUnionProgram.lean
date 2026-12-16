import Holant.CookUnion
import Holant.MachineJuxtapose

/-! Auxiliary distinguishing tests are combined by disjoint union. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire
open Oracle

variable {X D : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {G H : X → TwoWire Bool}

theorem Available.fixed (H : TwoWire Bool) :
    Available ε ok enc (fun _ => H) := by
  cases h : H.n with
  | zero =>
    have v : Known ε ok (atIndex enc (fun _ => H.n)) (fun y => y.2) := by
      intro S code a _ out _
      exact (Builds.const code []).congr
        (fun s => False.elim (Nat.not_lt_zero _ (lt_of_lt_of_eq (a s).2.isLt h)))
    exact ⟨.const _ _,v.map H.label,fun p => v.number (fun i => (H.wire (i,p)).1.val),
      fun p => v.map (fun i => (H.wire (i,p)).2)⟩
  | succ n =>
    have : NeZero H.n := ⟨by omega⟩
    have v : Known ε ok (atIndex enc (fun _ => H.n)) (fun y => y.2) :=
      Unary.asFin (Unary.index enc (fun _ => H.n))
    exact ⟨.const _ _,v.map H.label,fun p => v.number (fun i => (H.wire (i,p)).1.val),
      fun p => v.map (fun i => (H.wire (i,p)).2)⟩

theorem Available.union (h : Available ε ok enc H) (g : Available ε ok enc G) :
    Available ε ok enc (fun x => TwoWire.union (H x) (G x)) := by
  let m := fun x => (H x).n
  let n := fun x => (G x).n
  let U := fun x => TwoWire.union (H x) (G x)
  refine ⟨h.order.add g.order,?_,?_,?_⟩
  · apply Known.juxtapose h.order (n := n) (fun x => (U x).label)
    · apply h.tag.cong
      intro y
      simp only [U,Equiv.symm_apply_apply,Sum.elim_inl]
    · apply g.tag.cong
      intro y
      simp only [U,Equiv.symm_apply_apply,Sum.elim_inr]
  · intro p
    apply Builds.juxtapose h.order (n := n)
      (fun x i => Encoding.unary ((U x).wire (i,p)).1.val)
    · apply Builds.congr (h.next p)
      intro y
      unfold U
      rw [union_wire_left]
      rfl
    · apply Builds.congr ((h.order.atBase n).add (g.next p))
      intro y
      unfold U
      rw [union_wire_right]
      rfl
  · intro p
    apply Known.juxtapose h.order (n := n) (fun x i => ((U x).wire (i,p)).2)
    · apply (h.side p).cong
      intro y
      unfold U
      rw [union_wire_left]
    · apply (g.side p).cong
      intro y
      unfold U
      rw [union_wire_right]

def tests (w : List (TwoWire Bool)) (G : TwoWire Bool) :=
  w.foldr TwoWire.union G

theorem Available.tests (g : Available ε ok enc G) (w : List (TwoWire Bool)) :
    Available ε ok enc (fun x => TwoWire.tests w (G x)) := by
  induction w with
  | nil => exact g
  | cons H w ih => exact (Available.fixed H).union ih

theorem tests_value [Fintype D] (w : List (TwoWire Bool)) (G : TwoWire Bool)
    (T : Bool → Gate D) :
    (TwoWire.tests w G).value T = (w.map (fun H => H.value T)).prod * G.value T := by
  induction w with
  | nil => simp [TwoWire.tests]
  | cons H w ih =>
    change (TwoWire.union H (TwoWire.tests w G)).value T = _
    rw [union_value,ih]
    simp [mul_assoc]

end Holant.Cook.TwoWire
