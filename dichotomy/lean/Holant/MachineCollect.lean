import Holant.MachineProjection

/-!
# Uniform tabulation

At tick i the step receives a self-delimiting pair consisting of the
original input and the unary index. The accumulator keeps the concatenated
outputs for indices strictly below i. The proof bounds this accumulator
using a single time bound for the indexed program.
-/

set_option autoImplicit false

namespace Holant.Oracle
open Holant.Encoding (push push_length unary vector pack)

variable {X : Type} {n : X → ℕ} {enc : X → Word} {ε : Bool} {ok : Answer → Prop}

/-- Pairs of an instance and a legal index of its table. -/
abbrev Range (n : X → ℕ) := (x : X) × Fin (n x)

def atIndex (enc : X → Word) (n : X → ℕ) (a : Range n) :=
  push (enc a.1) (unary a.2.val)

/-- Producing a unary natural on the given promise. -/
abbrev Unary (ε : Bool) (ok : Answer → Prop) (enc : X → Word) (n : X → ℕ) :=
  Builds ε ok enc (fun x => unary (n x))

namespace Builds

def accumulated {m : ℕ} (f : Fin m → Word) (t : ℕ) : Word :=
  ((List.ofFn f).take t).flatten

@[simp] theorem accumulated_zero {m : ℕ} (f : Fin m → Word) : accumulated f 0 = [] := by
  simp [accumulated]

theorem accumulated_step {m t : ℕ} (f : Fin m → Word) (h : t < m) :
    accumulated f (t+1) = accumulated f t ++ f ⟨t,h⟩ := by
  unfold accumulated
  rw [List.take_succ_eq_append_getElem (by simpa using h)]
  simp

theorem accumulated_bound {m b : ℕ} (f : Fin m → Word) (h : ∀ i, (f i).length ≤ b)
    (t : ℕ) (ht : t ≤ m) : (accumulated f t).length ≤ m*b := by
  suffices h₀ : (accumulated f t).length ≤ t*b from
    h₀.trans (Nat.mul_le_mul_right _ ht)
  induction t with
  | zero => simp
  | succ t ih =>
    rw [accumulated_step f ht,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (Nat.le_of_succ_le ht)) (h _)

def record (enc : X → Word) (f : (x : X) → Fin (n x) → Word)
    (x : X) (t : ℕ) := push (push (enc x) (unary t)) (accumulated (f x) t)

theorem record_seed (enc : X → Word) (f : (x : X) → Fin (n x) → Word) :
    Builds ε ok enc (fun x => record enc f x 0) := by
  unfold record
  simp only [accumulated_zero]
  exact ((identity enc).field (const enc (unary 0))).field (const enc [])

theorem record_step (f : (x : X) → Fin (n x) → Word)
    (hf : Builds ε ok (atIndex enc n) (fun a => f a.1 a.2)) :
    Builds ε ok
      (fun a : Stage (fun x => unary (n x)) => record enc f a.1 a.2.val)
      (fun a => record enc f a.1 (a.2.val+1)) := by
  let stage := Stage (fun x => unary (n x))
  let lift : stage → Range n := fun a =>
    ⟨a.1,⟨a.2.val,by simpa [unary] using a.2.isLt⟩⟩
  let source : stage → Word := fun a => record enc f a.1 a.2.val
  let pair : stage → Word := fun a => atIndex enc n (lift a)
  let acc : stage → Word := fun a => accumulated (f a.1) a.2.val
  have hp : Builds ε ok source pair := first pair acc
  have ha : Builds ε ok source acc := second pair acc
  have hi : Builds ε ok source (fun a => unary a.2.val) :=
    hp.compose (second (fun a : stage => enc a.1) (fun a : stage => unary a.2.val))
  have hx : Builds ε ok source (fun a => enc a.1) :=
    hp.compose (first (fun a : stage => enc a.1) (fun a : stage => unary a.2.val))
  have hu : Builds ε ok source (fun a => unary (a.2.val+1)) :=
    ((const source [true]).append hi).congr (by intro a; simp [unary,List.replicate_succ])
  have h := (hx.field hu).field (ha.append (hp.compose (hf.pullback lift)))
  apply h.congr
  intro a
  unfold record
  rw [accumulated_step _ (lift a).2.isLt]

theorem record_bound (f : (x : X) → Fin (n x) → Word)
    (hn : Unary ε ok enc n)
    (hf : Builds ε ok (atIndex enc n) (fun a => f a.1 a.2)) :
    ∃ l : Bound, ∀ x, ∀ t ≤ (unary (n x)).length,
      (record enc f x t).length ≤ l.eval (enc x).length := by
  let size := fun x : X => (enc x).length
  have hsize := PolyCost.identity size
  have hn' : PolyCost size n := by simpa [unary] using hn.length
  have hc := PolyCost.const size
  have hk := (((hc 2).mul hsize).add (hc 1)).add hn'
  obtain ⟨p,hp⟩ := hf.length
  let limit := fun x => 2*size x + 1 + n x
  have hl : PolyCost size (fun x => p.eval (limit x)) :=
    hk.trans ⟨p,fun _ => le_rfl⟩
  obtain ⟨l, hb⟩ := (((hc 2).mul hk).add (hc 1)).add (hn'.mul hl)
  refine ⟨l,fun x t ht => le_trans ?_ (hb x)⟩
  simp only [unary,List.length_replicate] at ht
  have he (i : Fin (n x)) : (f x i).length ≤ p.eval (limit x) := by
    refine (hp ⟨x,i⟩).trans (p.eval_mono ?_)
    simp only [atIndex,push_length,unary,List.length_replicate,limit,size]
    omega
  have hlen := accumulated_bound (f x) he t ht
  simp only [record,push_length,unary,List.length_replicate,size]
  omega

theorem collect (f : (x : X) → Fin (n x) → Word)
    (hn : Unary ε ok enc n)
    (hf : Builds ε ok (atIndex enc n) (fun a => f a.1 a.2)) :
    Builds ε ok enc (fun x => (List.ofFn (f x)).flatten) := by
  have h := iterate (record enc f) hn (record_seed enc f) (record_step f hf)
    (record_bound f hn hf)
  have q := h.compose (second
    (fun x => push (enc x) (unary (unary (n x)).length))
    (fun x => accumulated (f x) (unary (n x)).length))
  apply q.congr
  intro x
  simp only [unary,List.length_replicate,accumulated]
  rw [List.take_of_length_le (by simp)]

theorem collect_vector (f : (x : X) → Fin (n x) → Word)
    (hn : Unary ε ok enc n)
    (hf : Builds ε ok (atIndex enc n) (fun a => f a.1 a.2)) :
    Builds ε ok enc (fun x => vector (f x)) := by
  have h := collect (fun x i => push (f x i) []) hn (hf.field (const _ []))
  apply h.congr
  intro x
  unfold vector
  change (List.ofFn ((fun w => push w []) ∘ f x)).flatten = _
  rw [← List.map_ofFn]
  have e (l : List Word) : (l.map (fun w => push w [])).flatten = pack l := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons,List.flatten_cons,ih,pack,← push_append,List.nil_append]
  exact e _

end Builds

end Holant.Oracle

