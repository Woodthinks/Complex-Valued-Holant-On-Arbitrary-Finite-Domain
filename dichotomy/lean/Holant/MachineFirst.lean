import Holant.MachineTables

/-! Selecting the first witness or failure from a list of trials. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open ClassicalSum Transitions

def response {E B : Type} : Except E (Option B) → Bool
  | .ok .none => false
  | _ => true

theorem first_response {E A : Type} {ι : Type} {D : ι → Type}
    (f : A → Except E (Option (Row D))) (l : List A) :
    ((l.map f).find? response).getD (.ok .none) = Learning.chooseFirst f l := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    rw [List.map_cons,List.find?_cons,Learning.chooseFirst]
    cases f t with
    | error v => rfl
    | ok v =>
      cases v with
      | none => exact ih
      | some _ => rfl

variable {X : Type} {enc : X → Word}
variable {A B E : X → Type} {a : ∀ x, A x → Word} {b : ∀ x, B x → Word} {e : ∀ x, E x → Word}

theorem has_response {v : ∀ x, Except (E x) (Option (B x))}
    (h : Tape enc (fun x => err (e x) (opt (b x))) v) :
    Tests enc (fun x => response (v x)) := by
  apply ((h.build.same (.const _ [true])).not.decide).cong
  intro x
  cases v x with
  | error _ => simp [response,err]
  | ok v => cases v <;> simp [response,err,opt]

theorem chooseFirst {S : X → Schema} {l : ∀ x, List (A x)}
    (h : Tape enc (fun x => array (a x)) l)
    {f : ∀ x, A x → Except (E x) (Option (Row (S x).D))}
    (hf : ∀ {Y : Type} {code : Y → Word} (r : Y → X) (t : ∀ y, A (r y)),
      Computes code (fun y => enc (r y)) → Tape code (fun y => a (r y)) t →
      Tape code (fun y => err (e (r y)) (opt (S (r y)).row)) (fun y => f (r y) (t y))) :
    Tape enc (fun x => err (e x) (opt (S x).row))
      (fun x => Learning.chooseFirst (f x) (l x)) := by
  have g := h.map (f := f) (b := fun x => err (e x) (opt (S x).row)) hf
  have t := g.find (p := fun _ => response) (fun _ _ _ hv => hv.has_response)
  exact (t.getD ((Tape.none _ _).ok _)).cong (fun _ => first_response _ _)

end Holant.Oracle.Tape
