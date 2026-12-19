import Holant.MachineBatch

/-! Collecting independent witness arrays, preserving the position
of the first failed or infeasible request. -/

set_option autoImplicit false
namespace Holant.Oracle.Tape
open ClassicalSum

section Gather
variable {E A : Type}

def gather : List (Except E (Option A)) → Except E (Option (List A))
  | [] => .ok (.some [])
  | t :: l => t.bind fun w =>
    match w with
    | .none => .ok .none
    | .some v => (gather l).bind fun s => .ok (s.map (v :: ·))

theorem gather_size (e : E → Word) (a : A → Word) (l : List (Except E (Option A))) :
    (err e (opt (array a)) (gather l)).length ≤
      (array (err e (opt a)) l).length + 2 := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    rw [array_cons,gather]
    cases t with
    | error v =>
      simp only [Except.bind,err,List.length_cons]
      omega
    | ok t =>
      cases t with
      | none =>
        simp only [Except.bind,err,opt,List.length_cons,List.length_nil]
        omega
      | some v =>
        cases h : gather l with
        | error u =>
          rw [h] at ih
          simp only [Except.bind,err,opt,List.length_cons] at ih ⊢
          omega
        | ok w =>
          rw [h] at ih
          cases w <;>
            simp only [Except.bind,err,opt,List.length_cons,List.length_nil,Option.map,
              array_cons] at ih ⊢ <;> omega

def sectionCode (a : A → Word) {n : ℕ} (v : Fin n → A) := array a (List.ofFn v)

theorem gather_eq {n : ℕ} (f : Fin n → Except E (Option A)) :
    gather (List.ofFn f) = (Learning.collect f).map (Option.map List.ofFn) := by
  induction n with
  | zero => simp [Learning.collect,gather,Except.map]
  | succ n ih =>
    rw [List.ofFn_succ,gather,Learning.collect,ih]
    cases f 0 with
    | error _ => rfl
    | ok v =>
      cases v with
      | none => rfl
      | some u =>
        cases Learning.collect (fun i : Fin n => f i.succ) with
        | error _ => rfl
        | ok w =>
          cases w with
          | none => rfl
          | some w => simp [List.ofFn_succ,Except.map,Except.bind]

end Gather

variable {X : Type} {enc : X → Word}
variable {A E : X → Type} {a : ∀ x, A x → Word} {e : ∀ x, E x → Word}

theorem gathered {l : ∀ x, List (Except (E x) (Option (A x)))}
    (h : Tape enc (fun x => array (err (e x) (opt (a x)))) l) :
    Tape enc (fun x => err (e x) (opt (array (a x)))) (fun x => gather (l x)) := by
  refine h.suffixes (fun _ => gather) ((nil _ _).some.ok _) ?_
    (h.build.length.add (.const _ 2)) ?_
  · intro Y code r v s _ hv _ hs
    simp only [gather]
    apply hv.bind
    intro Z src q t hq ht
    apply ht.splitOption
    · intro W input u _ hu
      exact ((Tape.none _ _).ok _).cong (fun y => by simp [hu])
    · intro W input u w hu hw he
      have t' := (hs.read q hq).read u hu
      apply Tape.cong (v := fun y => (gather (s (q (u y)))).bind (fun b =>
        Except.ok (b.map (w y :: ·))))
      · apply t'.bind
        intro V bytes p b hp hb
        apply Tape.ok
        apply hb.mapOption
        exact fun b _ hbe hbt => ((hw.read p hp).read b hbe).cons hbt
      · intro y
        simp [he]
  · exact fun x k _ =>
      (gather_size _ _ _).trans (Nat.add_le_add_right (array_mono _ (List.drop_sublist _ _)) _)

theorem collect {n : X → ℕ} {f : ∀ x, Fin (n x) → Except (E x) (Option (A x))}
    (hn : Counts enc n)
    (hf : Tape (atIndex enc n) (fun y => err (e y.1) (opt (a y.1))) (fun y => f y.1 y.2)) :
    Tape enc (fun x => err (e x) (opt (sectionCode (a x) (n := n x))))
      (fun x => Learning.collect (f x)) := by
  apply (ofFn hn hf).gathered.cast
  intro x
  rw [gather_eq]
  cases Learning.collect (f x) with
  | error _ => rfl
  | ok t => cases t <;> rfl

end Holant.Oracle.Tape
