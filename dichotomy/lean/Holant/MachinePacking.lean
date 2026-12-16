import Holant.MachineRepeat
import Holant.Encoding

/-!
# Programs for self-delimiting records

The delimiters and field coding are those of the Holant instance
encoding. A sequence of repeated records is materialized by a loop,
including all field markers.
-/

set_option autoImplicit false

namespace Holant.Oracle
open Holant.Encoding

theorem push_append (w r s : Word) :
    push w (r ++ s) = push w r ++ s := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [push,ih]

theorem push_map (w r : Word) :
    push w r = w.flatMap (fun b => [true,b]) ++ [false] ++ r := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [push,ih]

theorem pack_replicate (n : ℕ) (w : Word) :
    pack (List.replicate n w) = copies (push w []) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,pack,copies,ih,← push_append,List.nil_append]

theorem pack_map (x : Word) (f : Bool → Word) :
    pack (x.map f) = x.flatMap (fun b => push (f b) []) := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    rw [List.map_cons,pack,ih,List.flatMap_cons,← push_append,List.nil_append]

theorem vector_const {n : ℕ} (w : Word) :
    vector (fun _ : Fin n => w) = copies (push w []) n := by
  rw [vector,List.ofFn_const,pack_replicate]

namespace Builds

variable {X : Type} {enc f g : X → Word} {ε : Bool} {ok : Answer → Prop}

theorem field (hf : Builds ε ok enc f) (hg : Builds ε ok enc g) :
    Builds ε ok enc (fun x => push (f x) (g x)) :=
  (((hf.map (fun b => [true,b])).append (const enc [false])).append hg).congr
    (fun _ => (push_map _ _).symm)

/-- A fixed collection of fields whose individual contents are computed. -/
theorem vectorize {n : ℕ} (f : X → Fin n → Word)
    (hf : ∀ i, Builds ε ok enc (fun x => f x i)) :
    Builds ε ok enc (fun x => vector (f x)) := by
  induction n with
  | zero =>
    apply (const (ε := ε) (ok := ok) enc []).congr
    intro x
    simp [vector,pack]
  | succ n ih =>
    have ht := ih (fun x i => f x i.succ) (fun i => hf i.succ)
    apply ((hf 0).field ht).congr
    intro x
    simp [vector,List.ofFn_succ,pack]

theorem vector_repeat {n : X → ℕ} (hn : ∀ x, n x = (f x).length)
    (hf : Builds ε ok enc f) (hg : Builds ε ok enc g) :
    Builds ε ok enc (fun x => vector (fun _ : Fin (n x) => g x)) := by
  apply (hf.repeatWith (hg.field (const enc []))).congr
  intro x
  rw [vector_const,hn]

theorem repeated_fields (p : Bound) (hf : Builds ε ok enc f) :
    Builds ε ok enc (fun x => pack (List.replicate (p.eval (enc x).length) (f x))) := by
  apply ((hf.field (const enc [])).repeat_bound p).congr
  intro x
  rw [pack_replicate]

end Builds

end Holant.Oracle

