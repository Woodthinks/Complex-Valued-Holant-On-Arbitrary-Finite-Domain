import Holant.MachineTraverse
import Holant.ClassicalSweep
import Mathlib.Data.List.Dedup

/-! Duplicate removal by equality of computed colors. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open Encoding ClassicalSum

theorem packed_mono {l t : List Word} (h : l.Sublist t) :
    (pack l).length ≤ (pack t).length := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih =>
    rw [pack,push_length]
    exact ih.trans (Nat.le_add_left _ _)
  | cons_cons _ _ ih => rw [pack,pack,push_length,push_length]; exact Nat.add_le_add_left ih _

theorem array_mono {A : Type} (a : A → Word) {l t : List A} (h : l.Sublist t) :
    (array a l).length ≤ (array a t).length := by
  simp only [array,push_length,unary,List.length_replicate]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ h.length_le) _)
    (packed_mono (h.map a))

theorem array_bound {A : Type} (a : A → Word) (l : List A) {m n : ℕ}
    (hn : l.length ≤ n) (hm : ∀ t ∈ l, (a t).length ≤ m) :
    (array a l).length ≤ 2*n+1+n*(2*m+1) := by
  have aux : (pack (l.map a)).length ≤ l.length*(2*m+1) := by
    clear hn
    induction l with
    | nil => simp [pack]
    | cons t l ih =>
      rw [List.map_cons,pack,push_length,List.length_cons,Nat.succ_mul l.length,add_comm (l.length * _)]
      exact Nat.add_le_add (by have := hm t (by simp); omega)
        (ih (fun u hu => hm u (List.mem_cons_of_mem _ hu)))
  simp only [array,push_length,unary,List.length_replicate]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ hn) _)
    (aux.trans (Nat.mul_le_mul_right _ hn))

theorem retained {A B : Type} [DecidableEq B] (f : A → B) (l : List A) :
    (retain f l).Sublist l := by
  induction l with
  | nil => exact .refl _
  | cons t l ih =>
    rw [retain]
    split
    · exact ih.cons t
    · exact ih.cons_cons t

variable {X : Type} {enc : X → Word}
variable {A C : X → Type} {a : ∀ x, A x → Word} {l : ∀ x, List (A x)}

theorem retainBy [∀ x, DecidableEq (C x)] (h : Tape enc (fun x => array (a x)) l)
    (f : ∀ x, A x → C x)
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (v w : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) v →
      Tape code (fun y => a (r y)) w → Tests code (fun y => f (r y) (v y) = f (r y) (w y))) :
    Tape enc (fun x => array (a x)) (fun x => retain (f x) (l x)) := by
  refine h.suffixes (fun x => retain (f x)) (.nil _ _) ?_ h.build.length ?_
  · intro Y code r v t hr hv _ hs
    have p := hs.forall_mem (f := fun y w => f (r y) w ≠ f (r y) (v y))
      (fun q w hq hw => (hf (r ∘ q) _ _ (hr.read q hq) hw (hv.read q hq)).not)
    have b := p.not.iff (Q := fun y => f (r y) (v y) ∈ (retain (f (r y)) (t y)).map (f (r y)))
      (fun y => by simp)
    exact (choose b hs (hv.cons hs)).cong (fun y => by rw [retain])
  · exact fun x k _ => array_mono _ ((retained _ _).trans (List.drop_sublist _ _))

theorem dedup [∀ x, DecidableEq (A x)] (h : Tape enc (fun x => array (a x)) l)
    (inj : ∀ x, Function.Injective (a x)) :
    Tape enc (fun x => array (a x)) (fun x => (l x).dedup) := by
  apply (h.retainBy (fun _ => id) (fun r _ _ _ hv hw => hv.eq hw (fun y => inj (r y)))).cong
  intro x
  induction l x with
  | nil => rfl
  | cons t s ih => simp [List.dedup_cons',retain,ih]

end Holant.Oracle.Tape
