import Holant.MachineElementProduct

/-!
# Centered coefficients of a packed signed polynomial

Take base 2B+1. If the sum of absolute term coefficients is at most B,
all terms below position n have magnitude less than half the weight of
position n. Nearest-integer division followed by a centered remainder
therefore recovers the exact coefficient, including negative coefficients.
-/

set_option autoImplicit false
namespace Holant.Oracle
variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}

namespace Signed
variable {u : X → ℤ} {n : X → ℕ}

theorem div (hu : Signed ε ok enc u) (hn : Binary ε ok enc n) (hp : ∀ x, 0 < n x) :
    Signed ε ok enc (fun x => u x / (n x : ℤ)) := by
  have pos := (hu.1.div hn).signed
  have neg := ((((hu.2.sub (.const _ 1)).div hn).add (.const _ 1)).signed).neg
  apply ((hu.lt (.const _ 0)).signed neg pos).cong
  intro x
  have hn' : 0 < (n x : ℤ) := by exact_mod_cast hp x
  cases u x with
  | ofNat a => simp
  | negSucc a => rw [Int.negSucc_ediv a hn']; simp; rfl

theorem mod (hu : Signed ε ok enc u) (hn : Binary ε ok enc n) (hp : ∀ x, 0 < n x) :
    Signed ε ok enc (fun x => u x % (n x : ℤ)) :=
  (hu.sub (hn.signed.mul (hu.div hn hp))).cong (fun _ => Int.emod_def _ _ |>.symm)

end Signed

namespace Centered

def base (B : ℕ) := 2*B+1

def read (B n : ℕ) (z : ℤ) : ℤ :=
  ((z + ((base B ^ n / 2 : ℕ) : ℤ)) / ((base B ^ n : ℕ) : ℤ) + (B : ℤ)) %
    (base B : ℤ) - (B : ℤ)

theorem machine {u : X → ℤ} {n b : X → ℕ}
    (hu : Signed ε ok enc u) (hb : Binary ε ok enc b) (hn : Unary ε ok enc n) :
    Signed ε ok enc (fun x => read (b x) (n x) (u x)) := by
  have q : Binary ε ok enc (fun x => base (b x)) :=
    ((Binary.const _ 2).mul hb).add (.const _ 1)
  have p := q.pow hn
  have h := hu.add (p.div (.const _ 2)).signed
  have k := (h.div p (fun x => Nat.pow_pos (Nat.succ_pos _))).add hb.signed
  exact (k.mod q (fun _ => Nat.succ_pos _)).sub hb.signed

theorem recover (B n : ℕ) (u v w : ℤ)
    (hu : 2*|u| < (base B : ℤ)^n) (hv : |v| ≤ (B : ℤ)) :
    read B n (u + (base B : ℤ)^n * (v + (base B : ℤ)*w)) = v := by
  let R := base B ^ n
  have hr : (base B : ℤ)^n = (R : ℤ) := (Nat.cast_pow _ _).symm
  rw [hr] at hu
  have lo := le_abs_self u
  have hi := neg_le_abs u
  have v₁ := le_abs_self v
  have v₂ := neg_le_abs v
  have bp : (base B : ℤ) = 2 * B + 1 := by simp [base]
  have r₀ : (R : ℤ) ≠ 0 := by unfold R base; positivity
  have hr' : (u + ((R / 2 : ℕ) : ℤ)) / (R : ℤ) = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by omega)
  have e : (v + (B : ℤ)) % (base B : ℤ) = v + (B : ℤ) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  unfold read
  rw [hr,add_right_comm,Int.add_mul_ediv_left _ _ r₀,hr',zero_add,add_right_comm,
    Int.add_mul_emod_self_left,e,add_sub_cancel_right]

variable {J : Type} [Fintype J]

theorem coefficients (B n : ℕ) (f : J → ℕ) (c : J → ℤ)
    (small : ∑ j, |c j| ≤ (B : ℤ)) :
    read B n (∑ j, (base B : ℤ)^(f j) * c j) =
      ∑ j, if f j = n then c j else 0 := by
  let r := (base B : ℤ)
  let lo := fun j => if f j < n then r^(f j) * c j else 0
  let mid := fun j => if f j = n then c j else 0
  let hi := fun j => if n < f j then r^(f j-(n+1))*c j else 0
  have rp : 0 < r := by unfold r base; positivity
  have e (j : J) : r^(f j) * c j = lo j + r^n * (mid j + r * hi j) := by
    rcases lt_trichotomy (f j) n with h | h | h
    · simp [lo,mid,hi,h,ne_of_lt h,not_lt_of_ge h.le]
    · simp [lo,mid,hi,h]
    · simp only [lo,mid,hi,ite_eq_right (not_lt_of_ge h.le),ite_eq_right (ne_of_gt h),
        ite_eq_left h,zero_add,← mul_assoc,← pow_succ,← pow_add,
        Nat.add_sub_of_le (show n+1 ≤ f j by omega)]
  have total : (∑ j, (base B : ℤ)^(f j) * c j) =
      (∑ j, lo j) + r^n * ((∑ j, mid j) + r * ∑ j, hi j) := by
    change (∑ j, r^(f j) * c j) = _
    simp only [e,Finset.sum_add_distrib,← Finset.mul_sum]
  rw [total]
  apply recover B n (∑ j, lo j) (∑ j, mid j) (∑ j, hi j)
  · cases n with
    | zero => simp [lo]
    | succ k =>
      have h : |∑ j, lo j| ≤ r^k * (B : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine le_trans ?_ (mul_le_mul_of_nonneg_left small (pow_nonneg rp.le k))
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro j _
        unfold lo
        split
        · rw [abs_mul,abs_of_nonneg (pow_nonneg rp.le _)]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (show 1 ≤ r by omega) (by omega)) (abs_nonneg _)
        · rw [abs_zero]
          exact mul_nonneg (pow_nonneg rp.le _) (abs_nonneg _)
      refine (mul_le_mul_of_nonneg_left h (by decide : (0 : ℤ) ≤ 2)).trans_lt ?_
      change 2 * (r^k * B) < r^(k+1)
      rw [pow_succ,mul_left_comm]
      exact mul_lt_mul_of_pos_left (by unfold r base; simp) (pow_pos rp _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ small)
    apply Finset.sum_le_sum
    intro j _
    unfold mid
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _

end Centered
end Holant.Oracle
