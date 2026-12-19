import Holant.MachineTraceCode

/-! Bounding a backward pass by the input history and a single row. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Transitions Encoding ClassicalSum Traceback

namespace Schema
variable (S : Schema) (t : Row S.D → Bool) (p : Pins S.D) (u : Cursor S.D)

theorem jump_bound (g : Trail S.D) (x : Row S.D) :
    (Tape.opt unary (jump t g x).1).length ≤ (S.tracker g).length + 1 := by
  unfold jump
  split
  · exact Nat.zero_le _
  next v h =>
    have m := Tape.array_entry (Tape.pair S.table unary) (List.mem_of_find?_eq_some h)
    rw [tracker,push_length]
    rw [Tape.pair,push_length] at m
    simp only [Tape.opt,List.length_cons]
    omega

theorem step_bound (q : Layer S.D) :
    (Tape.opt unary (step t p u q).1).length ≤ (S.layer q).length + 1 := by
  unfold step
  split
  · exact Nat.zero_le _
  next v h =>
    obtain ⟨i,_,hi⟩ := Option.bind_eq_some_iff.mp h
    have m := Tape.array_entry S.tracker (List.mem_of_getElem? hi)
    rw [layer,Tape.pair,push_length]
    exact (S.jump_bound _ v _).trans (Nat.add_le_add_right (by omega) _)

theorem pass_bound (b : Bank S.D) :
    (Tape.opt unary (b.foldl (Traceback.step t p) u).1).length ≤
      (Tape.opt unary u.1).length + (S.bank b).length + 1 := by
  induction b generalizing u with
  | nil => simp only [List.foldl_nil]; omega
  | cons q b ih =>
    have e := ih (step t p u q)
    have f := S.step_bound t p u q
    rw [List.foldl_cons,bank,Tape.array_cons]
    unfold bank at e
    omega

end Schema

variable {X : Type} {enc : X → Word} {S : X → Schema} {d : ℕ}
variable {t : ∀ x, Row (S x).D → Bool} {p : ∀ x, Pins (S x).D}
variable {u : ∀ x, Cursor (S x).D} {b : ∀ x, Bank (S x).D}

theorem Checkable.traceback (f : Checkable enc S t) (h : Catalogued enc S d)
    (hp : Tape enc (fun x => (S x).pins) p)
    (hb : Tape enc (fun x => (S x).bank) b) (hu : Tape enc (fun x => (S x).cursor) u) :
    Tape enc (fun x => (S x).row)
      (fun x => Traceback.locate (devices (t x) (p x) (b x)) (u x)) := by
  have a : Tape enc (fun x => (S x).cursor)
      (fun x => (b x).foldl (Traceback.step (t x) (p x)) (u x)) := by
    refine hb.prefixes (fun x s => s.foldl (Traceback.step (t x) (p x)) (u x)) hu ?_
      (((hu.fst.build.length.add hb.build.length).add (.const _ 1)).field h.span) ?_
    · intro Y code r v s hr hv _ hs
      have a : Checkable code (fun y => S (r y)) (fun y => t (r y)) := f.read r hr
      exact (a.step (h.read r hr) (hp.read _ hr) hs hv).cong
        (fun y => by rw [List.foldl_append]; rfl)
    · intro x k _
      rw [Schema.cursor,Tape.pair,push_length,fieldSize]
      apply Nat.add_le_add _ ((S x).row_bound (h.narrow x) _)
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul_left
      apply ((S x).pass_bound _ _ _ _).trans
      exact Nat.add_le_add_right
        (Nat.add_le_add_left (Tape.array_mono _ (List.take_sublist _ _)) _) _
  exact a.snd.cong (fun _ => Traceback.traceback _ _ _ _)

end Holant.Oracle
