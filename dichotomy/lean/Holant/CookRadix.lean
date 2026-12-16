import Holant.CookIndependent
import Holant.MachineBits
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extraction of one coefficient by a binary window

At base B greater than the number of assignments, no coefficient of
the score enumerator causes a carry. A single evaluation at B therefore
contains every exact score count. For B = 2^d the decoder is a compiled
drop followed by a canonicalized prefix.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook

variable {X : Type} [Fintype X]

theorem models_filter (p : X → Prop) [DecidablePred p] : models p = (Finset.univ.filter p).card := by
  exact (congrArg (@Fintype.card {x // p x}) (Subsingleton.elim _ _)).trans
    (Fintype.card_subtype p)

def packed (d : ℕ) (score : X → ℕ) := ∑ x, ((2 : ℕ)^d)^(score x)

private theorem bounded_total {b k : ℕ} (hb : Fintype.card X < b) {f : X → ℕ}
    (h : ∀ x, f x ≤ b^k) : ∑ x, f x < b^(k+1) := by
  have bp : 0 < b := Nat.zero_lt_of_lt hb
  calc
    _ ≤ ∑ _ : X, b^k := Finset.sum_le_sum (fun x _ => h x)
    _ = Fintype.card X * b^k := by simp
    _ < b * b^k := Nat.mul_lt_mul_of_pos_right hb (Nat.pow_pos bp)
    _ = _ := (pow_succ' b k).symm

theorem packed_size (d k : ℕ) (score : X → ℕ) (h : Fintype.card X < 2^d)
    (hk : ∀ x, score x ≤ k) : (packed d score).bits.length ≤ d * (k+1) := by
  rw [Nat.size_eq_bits_len,Nat.size_le,pow_mul]
  exact bounded_total h fun x => Nat.pow_le_pow_right (by positivity) (hk x)

theorem coefficient (b m : ℕ) (score : X → ℕ) (hb : Fintype.card X < b) :
    (∑ x, b^(score x)) / b^m % b = models (fun x => score x = m) := by
  classical
  let low := fun x => if score x < m then b^(score x) else 0
  let mid := fun x => if score x = m then 1 else 0
  let hi := fun x => if m < score x then b^(score x - (m+1)) else 0
  have bp : 0 < b := Nat.zero_lt_of_lt hb
  have splitScore : ∀ x, b^(score x) = low x + b^m * (mid x + b * hi x) := by
    intro x
    rcases lt_trichotomy (score x) m with h | h | h
    · simp [low,mid,hi,h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [low,mid,hi,h]
    · simp only [low,mid,hi,ite_eq_right (not_lt_of_ge h.le),ite_eq_right (ne_of_gt h),
        ite_eq_left h,Nat.zero_add,← Nat.mul_assoc,← pow_succ,← pow_add,
        Nat.add_sub_of_le (show m+1 ≤ score x by omega)]
  have total : (∑ x, b^(score x)) =
      (∑ x, low x) + b^m * ((∑ x, mid x) + b * ∑ x, hi x) := by
    simp only [splitScore,Finset.sum_add_distrib,← Finset.mul_sum]
  have small : (∑ x, low x) < b^m := by
    cases m with
    | zero => simp [low]
    | succ k =>
      apply bounded_total hb
      intro x
      unfold low
      split
      · exact Nat.pow_le_pow_right bp (by omega)
      · exact Nat.zero_le _
  have card : (∑ x, mid x) = models (fun x => score x = m) := by
    unfold mid
    rw [Finset.sum_boole,Nat.cast_id,models_filter]
  have small' : (∑ x, mid x) < b := by
    rw [card,models_filter]
    exact lt_of_le_of_lt (Finset.card_le_univ _) hb
  rw [total,Nat.add_mul_div_left _ _ (Nat.pow_pos bp),Nat.div_eq_of_lt small,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small',card]

theorem packed_digit {p : X → Prop} (d m : ℕ) (score : X → ℕ)
    (h : Fintype.card X < 2^d) (hm : ∀ x, score x = m ↔ p x) :
    packed d score / 2^(d*m) % 2^d = models p := by
  rw [packed,pow_mul,coefficient _ _ _ h]
  exact congrArg models (funext fun x => propext (hm x))

end Holant.Cook
