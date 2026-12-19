import Holant.MachineSchema

/-! Executing a batch of fallible operations, with the first failure
propagated unchanged. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open ClassicalSum Encoding

theorem array_cons {A : Type} (a : A → Word) (x : A) (l : List A) :
    (array a (x :: l)).length = (array a l).length + 2*(a x).length + 3 := by
  simp only [array,push_length,List.length_cons,unary,List.length_replicate,List.map_cons,pack]
  omega

theorem batch_map {E A B : Type} (f : A → Except E B) (l : List A) :
    Learning.batch id (l.map f) = Learning.batch f l := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [Learning.batch,List.map_cons,id_eq,ih]

theorem batch_size {E B : Type} (e : E → Word) (b : B → Word) (l : List (Except E B)) :
    (err e (array b) (Learning.batch id l)).length ≤
      (array (err e b) l).length + 1 := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    rw [array_cons,Learning.batch]
    cases t with
    | error v =>
      simp only [Except.bind,id_eq,err,List.length_cons]
      omega
    | ok v =>
      cases h : Learning.batch id l with
      | error u =>
        rw [h] at ih
        simp only [Except.bind,id_eq,err,List.length_cons] at ih ⊢
        omega
      | ok w =>
        rw [h] at ih
        simp only [Except.bind,id_eq,err,List.length_cons,array_cons] at ih ⊢
        omega

variable {X : Type} {enc : X → Word}
variable {A B E : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word} {e : ∀ x, E x → Word}

theorem batch_id {l : ∀ x, List (Except (E x) (B x))}
    (h : Tape enc (fun x => array (err (e x) (b x))) l) :
    Tape enc (fun x => err (e x) (array (b x))) (fun x => Learning.batch id (l x)) := by
  refine h.suffixes (fun _ => Learning.batch id) ((nil _ _).ok _) ?_
    (h.build.length.add (.const _ 1)) ?_
  · intro Y code r v s _ hv _ hs
    simp only [Learning.batch,id_eq]
    apply hv.bind
    intro Z src q t hq ht
    apply (hs.read q hq).bind
    intro W input u w hu hw
    exact ((ht.read u hu).cons hw).ok _
  · intro x k _
    exact (batch_size _ _ _).trans (Nat.add_le_add_right (array_mono _ (List.drop_sublist _ _)) _)

theorem batch {l : ∀ x, List (A x)} (h : Tape enc (fun x => array (a x)) l)
    {f : ∀ x, A x → Except (E x) (B x)}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => err (e (r y)) (b (r y))) (fun y => f (r y) (t y))) :
    Tape enc (fun x => err (e x) (array (b x))) (fun x => Learning.batch (f x) (l x)) :=
  (h.map (f := f) hf).batch_id.cong (fun _ => batch_map _ _)

end Holant.Oracle.Tape
