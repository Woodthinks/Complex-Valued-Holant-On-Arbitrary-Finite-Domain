import Holant.MachineScan
import Holant.MachineBits

/-!
# Binary addition

The invariant is a carry and a little-endian word of processed bits.
The proof tracks its value together with the two unprocessed quotients,
and the emitted word is normalized only once, after the final carry.
-/

set_option autoImplicit false
namespace Holant.Oracle

abbrev Binary (ε : Bool) (ok : Answer → Prop) {X : Type} (enc : X → Word) (n : X → ℕ) :=
  Builds ε ok enc (fun x => (n x).bits)

theorem value_append (u w : Word) :
    value (u ++ w) = value u + 2^u.length * value w := by
  induction u with
  | nil => simp [value]
  | cons b u ih =>
    rw [List.cons_append,value,ih,Nat.bit_add',Nat.bit_false_apply,
      List.length_cons,pow_succ',Nat.mul_assoc,value]

@[simp] theorem value_single (b : Bool) : value [b] = b.toNat := by
  simp [value,Nat.bit_val]

def digit (n k : ℕ) := ((n.bits.drop k).head?).getD false

theorem digit_split (n k : ℕ) :
    n / 2^k = (digit n k).toNat + 2 * (n / 2^(k+1)) := by
  have e (j : ℕ) : value (n.bits.drop j) = n / 2^j := by rw [value_drop,value_bits]
  rw [← e,← e,← List.drop_drop]
  unfold digit
  cases n.bits.drop k with
  | nil => simp [value]
  | cons b w => simp [value,Nat.bit_val,Nat.add_comm]

theorem div_past_end (n k : ℕ) (h : n.bits.length ≤ k) : n / 2^k = 0 := by
  rw [Nat.size_eq_bits_len,Nat.size_le] at h
  exact Nat.div_eq_of_lt h

namespace Adder

def full (x y c : Bool) : Bool × Bool :=
  ((x && y) || (x && c) || (y && c),xor (xor x y) c)

theorem full_value (x y c : Bool) :
    (full x y c).2.toNat + 2 * (full x y c).1.toNat = c.toNat + x.toNat + y.toNat := by
  cases x <;> cases y <;> cases c <;> decide

def state (a b : ℕ) : ℕ → Bool × Word
  | 0 => (false,[])
  | k+1 =>
    let old := state a b k
    let next := full (digit a k) (digit b k) old.1
    (next.1,old.2 ++ [next.2])

theorem length (a b t : ℕ) : (state a b t).2.length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [state,List.length_append,List.length_cons,List.length_nil,ih]

theorem invariant (a b t : ℕ) :
    value (state a b t).2 + 2^t * ((state a b t).1.toNat + a/2^t + b/2^t) = a+b := by
  induction t with
  | zero => simp [state,value]
  | succ t ih =>
    rw [state]
    dsimp only
    rw [value_append,length,value_single,pow_succ]
    conv_rhs => rw [← ih]
    conv_rhs => rw [digit_split a t,digit_split b t]
    rw [← pow_succ]
    have h := full_value (digit a t) (digit b t) (state a b t).1
    generalize (state a b t).1 = c at *
    generalize value (state a b t).2 = u
    generalize (digit a t) = x at *
    generalize (digit b t) = y at *
    generalize a / 2^(t+1) = r
    generalize b / 2^(t+1) = s
    rw [pow_succ]
    calc
      _ = u + 2^t * ((full x y c).2.toNat + 2 * (full x y c).1.toNat + 2*r + 2*s) := by ring
      _ = _ := by rw [h]; ring

def record (a b t : ℕ) := (state a b t).1 :: (state a b t).2

theorem answer (a b t : ℕ) (ha : a.bits.length ≤ t) (hb : b.bits.length ≤ t) :
    value ((state a b t).2 ++ [(state a b t).1]) = a+b := by
  rw [value_append,length,value_single]
  simpa only [div_past_end a t ha,div_past_end b t hb,Nat.add_zero] using invariant a b t

end Adder

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {a b k : X → ℕ}

namespace Binary
open Adder

theorem const (enc : X → Word) (n : ℕ) : Binary ε ok enc (fun _ => n) :=
  Builds.const enc n.bits

theorem read {Y : Type} {code : Y → Word} (h : Binary ε ok enc a)
    (f : Y → X) (hf : Builds ε ok code (fun y => enc (f y))) :
    Binary ε ok code (fun y => a (f y)) := hf.compose (h.pullback f)

theorem cong (h : Binary ε ok enc a) (e : ∀ x, a x = b x) : Binary ε ok enc b :=
  h.congr (fun _ => congrArg Nat.bits (e _))

theorem size (h : Binary ε ok enc a) : Unary ε ok enc (fun x => (a x).bits.length) :=
  Unary.length h

theorem bitAt (ha : Binary ε ok enc a) (hk : Unary ε ok enc k) :
    Known ε ok enc (fun x => digit (a x) (k x)) :=
  (ha.drop hk).head.map (fun z => z.getD false)

theorem add (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Binary ε ok enc (fun x => a x + b x) := by
  let n := fun x => (a x).bits.length + (b x).bits.length
  have hn : Unary ε ok enc n := ha.size.add hb.size
  have r : Builds ε ok enc (fun x => record (a x) (b x) (n x)) := by
    apply Builds.scan (fun x => record (a x) (b x)) hn (Builds.const enc [false]) ?_
      (hn.add (.const _ 1)).size ?_
    · intro Y code f k _ hf hk hs
      have x := (ha.read f hf).bitAt hk
      have y := (hb.read f hf).bitAt hk
      have c : Known ε ok code (fun z => (state (a (f z)) (b (f z)) (k z)).1) :=
        hs.head.map (fun u => u.getD false)
      have nxt := (x.map₂ y full).map₂ c (fun f b => f b)
      have w := hs.drop (Unary.const code 1)
      exact (nxt.output (fun p => [p.1])).append (w.append (nxt.output (fun p => [p.2])))
    · intro x t ht
      simp only [record,List.length_cons,Adder.length]
      omega
  have h := (r.drop (.const _ 1)).append (r.take (.const _ 1))
  apply h.canonical.congr
  intro x
  exact congrArg Nat.bits (answer _ _ (n x) (Nat.le_add_right _ _) (Nat.le_add_left _ _))

end Binary

theorem Unary.binary (hk : Unary ε ok enc k) : Binary ε ok enc k := by
  apply Builds.scan (fun _ n => n.bits) hk (Builds.const enc (Nat.bits 0)) ?_ hk.size ?_
  · intro Y code a i _ _ _ hs
    exact Binary.add (a := i) hs (.const _ 1)
  · intro x i hi
    rw [Nat.size_eq_bits_len]
    exact (Nat.size_le.mpr (show i < 2^i from Nat.lt_two_pow_self)).trans hi

end Holant.Oracle
