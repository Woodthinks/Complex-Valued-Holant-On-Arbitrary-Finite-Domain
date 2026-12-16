import Holant.MachineQuotient

/-! Sums and products of polynomially many binary integers. The indexed
subroutine runs on a record containing the original input and a unary
index. Its own output bound gives a uniform width for all entries.
-/

set_option autoImplicit false
namespace Holant.Oracle
open Holant.Encoding (push push_length unary)

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {n : X → ℕ}

theorem Builds.uniform {w : Range n → Word} (hn : Unary ε ok enc n)
    (h : Builds ε ok (atIndex enc n) w) :
    ∃ b : X → ℕ, PolyCost (fun x => (enc x).length) b ∧
      ∀ x (i : Fin (n x)), (w ⟨x,i⟩).length ≤ b x := by
  obtain ⟨p,hp⟩ := h.length
  let len := fun x => (enc x).length
  have c := PolyCost.const len
  have lim := (((c 2).mul (PolyCost.identity len)).add (c 1)).add hn.size
  refine ⟨fun x => p.eval (2*len x+1+n x),lim.trans ⟨p,fun _ => le_rfl⟩,?_⟩
  intro x i
  refine (hp ⟨x,i⟩).trans (p.eval_mono ?_)
  simp only [atIndex,push_length,unary,List.length_replicate,len]
  omega

theorem Builds.argument {Y : Type} {code : Y → Word} (a : Y → X)
    (i : (y : Y) → Fin (n (a y))) (ha : Builds ε ok code (fun y => enc (a y)))
    (hi : Unary ε ok code (fun y => (i y).val)) :
    Builds ε ok code (fun y => atIndex enc n ⟨a y,i y⟩) := ha.field hi

theorem value_length (w : Word) : (value w).bits.length ≤ w.length := by
  rw [Nat.size_eq_bits_len,Nat.size_le]
  induction w with
  | nil => simp [value]
  | cons b w ih => exact Nat.bit_lt_two_pow_succ_iff.mpr ih

namespace Binary

theorem size_add (a b : ℕ) : (a+b).bits.length ≤ a.bits.length+b.bits.length+1 := by
  let k := a.bits.length+b.bits.length
  have e := Adder.answer a b k (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  rw [← e]
  refine (value_length _).trans ?_
  simp [Adder.length,k]

theorem fold (f : (x : X) → Fin (n x) → ℕ) (s : X → ℕ → ℕ) (op : ℕ → ℕ → ℕ) (z : ℕ)
    (seed : ∀ x, s x 0 = z)
    (succ : ∀ x (i : Fin (n x)), s x (i.val+1) = op (s x i.val) (f x i))
    (grow : ∀ a b, (op a b).bits.length ≤ a.bits.length + (b.bits.length+1))
    (step : ∀ {Y : Type} {code : Y → Word} {a b : Y → ℕ},
      Binary ε ok code a → Binary ε ok code b → Binary ε ok code (fun y => op (a y) (b y)))
    (hn : Unary ε ok enc n)
    (hf : Binary ε ok (atIndex enc n) (fun y => f y.1 y.2)) :
    Binary ε ok enc (fun x => s x (n x)) := by
  obtain ⟨b,hb,bd⟩ := Builds.uniform hn hf
  have c := PolyCost.const (fun x => (enc x).length)
  have sz := (c z.bits.length).add (hn.size.mul (hb.add (c 1)))
  apply scan s hn ((const _ z).cong (fun x => (seed x).symm)) ?_ sz ?_
  · intro Y code a k hk ha hi hs
    let i := fun y => (⟨k y,hk y⟩ : Fin (n (a y)))
    have q := Builds.argument a i ha hi
    have h := hf.read (fun y => ⟨a y,i y⟩) q
    exact (step hs h).cong (fun y => (succ (a y) (i y)).symm)
  · intro x k hk
    suffices e : (s x k).bits.length ≤ z.bits.length + k*(b x + 1) from
      e.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)
    induction k with
    | zero => simp [seed]
    | succ k ih =>
      rw [succ x ⟨k,hk⟩,Nat.succ_mul,← Nat.add_assoc]
      exact (grow _ _).trans (Nat.add_le_add (ih (by omega)) (Nat.add_le_add_right (bd x _) _))

theorem sum (f : (x : X) → Fin (n x) → ℕ) (hn : Unary ε ok enc n)
    (hf : Binary ε ok (atIndex enc n) (fun y => f y.1 y.2)) :
    Binary ε ok enc (fun x => ∑ i, f x i) := by
  let s := fun x i => ((List.ofFn (f x)).take i).sum
  have step (x) (i : Fin (n x)) : s x (i.val+1) = s x i.val + f x i := by
    unfold s
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  have h := fold f s (· + ·) 0 (fun _ => rfl) step
    (fun a b => by rw [← Nat.add_assoc]; exact size_add a b) add hn hf
  exact h.cong (fun x => by simp [s,List.take_of_length_le (by simp :
    (List.ofFn (f x)).length ≤ n x),Fin.sum_ofFn])

theorem product (f : (x : X) → Fin (n x) → ℕ) (hn : Unary ε ok enc n)
    (hf : Binary ε ok (atIndex enc n) (fun y => f y.1 y.2)) :
    Binary ε ok enc (fun x => ∏ i, f x i) := by
  let s := fun x i => ((List.ofFn (f x)).take i).prod
  have step (x) (i : Fin (n x)) : s x (i.val+1) = s x i.val * f x i := by
    unfold s
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  have h := fold f s (· * ·) 1 (fun _ => rfl) step
    (fun a b => (size_mul a b).trans (Nat.add_le_add_left (Nat.le_succ _) _)) mul hn hf
  exact h.cong (fun x => by simp [s,List.take_of_length_le (by simp :
    (List.ofFn (f x)).length ≤ n x),Fin.prod_ofFn])

variable {I : Type} [Fintype I]

theorem sum_fixed {f : X → I → ℕ} (h : ∀ i, Binary ε ok enc (fun x => f x i)) :
    Binary ε ok enc (fun x => ∑ i, f x i) := by
  classical
  suffices e : ∀ s : Finset I, Binary ε ok enc (fun x => ∑ i ∈ s, f x i) from e _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const (ε := ε) (ok := ok) enc 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

theorem product_fixed {f : X → I → ℕ} (h : ∀ i, Binary ε ok enc (fun x => f x i)) :
    Binary ε ok enc (fun x => ∏ i, f x i) := by
  classical
  suffices e : ∀ s : Finset I, Binary ε ok enc (fun x => ∏ i ∈ s, f x i) from e _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using const (ε := ε) (ok := ok) enc 1
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end Binary
end Holant.Oracle
