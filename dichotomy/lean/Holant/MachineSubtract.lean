import Holant.MachineAdder

/-!
# Binary comparison and subtraction

For a common width k, adding a to the complemented b and then adding one
gives 2^k + a − b. The carry at width k decides b ≤ a. On this branch
the low k bits are exactly the difference.
-/

set_option autoImplicit false
namespace Holant.Oracle
open Holant.Encoding (unary)

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word} {a b k : X → ℕ}

theorem Known.binary {p : X → Prop} [∀ x, Decidable (p x)]
    (hp : Known ε ok enc p) (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Binary ε ok enc (fun x => if p x then a x else b x) := by
  apply (hp.select ha hb).congr
  intro x
  dsimp only
  split <;> rfl

theorem Unary.zeros (h : Unary ε ok enc k) :
    Builds ε ok enc (fun x => List.replicate (k x) false) := by
  apply (h.map (fun _ => [false])).congr
  intro x
  unfold unary
  induction k x with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

namespace Binary

def invert (w : Word) := w.flatMap fun b => [!b]

theorem value_invert (w : Word) : value (invert w) + value w + 1 = 2^w.length := by
  induction w with
  | nil => simp [invert,value]
  | cons b w ih =>
    change value ((!b) :: invert w) + value (b :: w) + 1 = _
    rw [value,value,Nat.bit_val,Nat.bit_val,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;>
      omega

theorem value_zero (k : ℕ) : value (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,value,ih,Nat.bit_false_zero]

theorem complement (hb : Binary ε ok enc b) (hk : Unary ε ok enc k)
    (h : ∀ x, (b x).bits.length ≤ k x) :
    Binary ε ok enc (fun x => 2^(k x) - b x - 1) := by
  have word := hb.append (hk.sub hb.size).zeros
  apply (word.map (fun bit => [!bit])).canonical.congr
  intro x
  let w := (b x).bits ++ List.replicate (k x - (b x).bits.length) false
  have he : w.length = k x := by
    rw [List.length_append,List.length_replicate,Nat.add_sub_of_le (h x)]
  have hv : value w = b x := by
    rw [value_append,value_zero,value_bits,Nat.mul_zero,Nat.add_zero]
  have eq := value_invert w
  rw [he,hv] at eq
  exact congrArg Nat.bits (show value (invert w) = 2^(k x) - b x - 1 by omega)

theorem low (ha : Binary ε ok enc a) (hk : Unary ε ok enc k) :
    Binary ε ok enc (fun x => a x % 2^(k x)) := by
  apply (ha.take hk).canonical.congr
  intro x
  rw [value_take,value_bits]

theorem shift (ha : Binary ε ok enc a) (hk : Unary ε ok enc k) :
    Binary ε ok enc (fun x => a x / 2^(k x)) := by
  apply (ha.drop hk).canonical.congr
  intro x
  rw [value_drop,value_bits]

theorem high (ha : Binary ε ok enc a) (hk : Unary ε ok enc k) :
    Known ε ok enc (fun x => 2^(k x) ≤ a x) := by
  apply (hk.lt ha.size).iff
  intro x
  rw [Nat.size_eq_bits_len,Nat.lt_size]

theorem bound (a k : ℕ) (h : a.bits.length ≤ k) : a < 2^k :=
  Nat.size_le.mp (by rwa [Nat.size_eq_bits_len] at h)

theorem biased (ha : Binary ε ok enc a) (hb : Binary ε ok enc b)
    (hk : Unary ε ok enc k) (h : ∀ x, (b x).bits.length ≤ k x) :
    Binary ε ok enc (fun x => 2^(k x) + a x - b x) := by
  apply ((ha.add (hb.complement hk h)).add (.const _ 1)).cong
  intro x
  have := bound _ _ (h x)
  omega

theorem le (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Known ε ok enc (fun x => a x ≤ b x) := by
  apply ((hb.biased ha ha.size (fun _ => le_rfl)).high ha.size).iff
  intro x
  have := bound (a x) _ le_rfl
  omega

theorem lt (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Known ε ok enc (fun x => a x < b x) :=
  (hb.le ha).not.iff (fun _ => not_le)

theorem eq (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Known ε ok enc (fun x => a x = b x) :=
  ((ha.le hb).and (hb.le ha)).iff (fun _ => le_antisymm_iff.symm)

theorem sub (ha : Binary ε ok enc a) (hb : Binary ε ok enc b) :
    Binary ε ok enc (fun x => a x - b x) := by
  let k := fun x => (a x).bits.length + (b x).bits.length
  have hk : Unary ε ok enc k := ha.size.add hb.size
  have s := ha.biased hb hk (fun _ => Nat.le_add_left _ _)
  apply ((hb.le ha).binary (s.low hk) (.const _ 0)).cong
  intro x
  have hh : a x < 2^(k x) := bound _ _ (Nat.le_add_right _ _)
  split
  · rename_i h
    rw [Nat.add_sub_assoc h,Nat.add_mod_left,Nat.mod_eq_of_lt ((Nat.sub_le _ _).trans_lt hh)]
  · omega

end Binary
end Holant.Oracle
