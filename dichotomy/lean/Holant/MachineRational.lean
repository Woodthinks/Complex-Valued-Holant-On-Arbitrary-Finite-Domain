import Holant.MachineGCD
import Mathlib.Data.Rat.Lemmas

/-! Canonical rational outputs. The greatest common divisor is computed
on binary inputs before serialization of numerator and denominator. -/

set_option autoImplicit false
namespace Holant.Oracle.Signed
open Encoding

variable {X : Type} {ε : Bool} {ok : Answer → Prop} {enc : X → Word}
variable {a b : X → ℤ} {d : X → ℕ}

theorem sign (ha : Signed ε ok enc a) : Signed ε ok enc (fun x => (a x).sign) := by
  apply ((ha.lt (.const _ 0)).signed (.const _ (-1)) (ha.zero.signed (.const _ 0) (.const _ 1))).cong
  intro x
  cases a x with
  | ofNat n => cases n <;> rfl
  | negSucc n => simp [Int.sign]

theorem exactDiv (ha : Signed ε ok enc a) (hd : Binary ε ok enc d)
    (dv : ∀ x, (d x : ℤ) ∣ a x) : Signed ε ok enc (fun x => a x / d x) := by
  have v := (ha.absol.div hd).signed
  apply ((ha.lt (.const _ 0)).signed v.neg v).cong
  intro x
  simp only [Int.natCast_ediv,Int.natCast_natAbs]
  split
  · rename_i e
    rw [abs_of_neg e,Int.neg_ediv_of_dvd (dv x),neg_neg]
  · rw [abs_of_nonneg (by omega)]

theorem rational_write (ha : Signed ε ok enc a) (hb : Signed ε ok enc b) :
    Builds ε ok enc (fun x => rational ((a x : ℚ) / (b x : ℚ))) := by
  have g : Binary ε ok enc (fun x => (b x).gcd (a x)) := hb.absol.gcd ha.absol
  have h : Signed ε ok enc (fun x => (Rat.divInt (a x) (b x)).num) := by
    apply ((hb.sign.mul ha).exactDiv g
      (fun x => dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)).cong
    intro x
    rw [Rat.num_divInt]
  have k : Binary ε ok enc (fun x => (Rat.divInt (a x) (b x)).den) := by
    apply (hb.zero.binary (.const _ 1) (hb.absol.div g)).cong
    intro x
    rw [Rat.den_divInt]
  apply (h.integer_write.field k).congr
  intro x
  rw [Rat.intCast_div_eq_divInt]
  rfl

theorem pow (ha : Signed ε ok enc a) (hd : Unary ε ok enc d) :
    Signed ε ok enc (fun x => a x ^ d x) := by
  have p : Signed ε ok enc (fun x => a x ^ (2 * (d x / 2))) := by
    apply ((ha.absol.mul ha.absol).pow (hd.div (.const _ 2))).signed.cong
    intro x
    rw [Nat.cast_pow,Nat.cast_mul,Int.natCast_natAbs,pow_mul,← sq,sq_abs]
  apply ((hd.mod (.const _ 2)).zero.signed p (p.mul ha)).cong
  intro x
  split
  · rw [show 2 * (d x / 2) = d x from by omega]
  · rw [← pow_succ,show 2 * (d x / 2) + 1 = d x from by omega]

end Holant.Oracle.Signed
