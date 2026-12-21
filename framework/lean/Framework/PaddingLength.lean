import Framework.SignAlphabet

/-! The auxiliary length is a positive representative of the required residue. For odd p and even data arity it is odd and strictly less than twice p. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.OddLift


def pad (p n : ℕ) := 2*p-((n+p)%(2*p))

variable {p : ℕ} (a : 0<p)
include a

theorem positive (n) : 0<pad p n := Nat.sub_pos_of_lt (Nat.mod_lt _ (by omega))

theorem decomposed (n) :
    n+pad p n=p+2*p*((n+p)/(2*p)) := by
  have k := Nat.mod_add_div (n+p) (2*p)
  have h := Nat.mod_lt (n+p) (show 0<2*p by omega)
  unfold pad
  omega

theorem congruent (n) : n+pad p n ≡ p [MOD 2*p] := by
  rw [decomposed a n]
  exact Nat.ModEq.symm ((Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr
    (by rw [Nat.add_sub_cancel_left];exact dvd_mul_right _ _))

theorem divides (n) : p ∣ n+pad p n := by
  rw [decomposed a n]
  exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem dummy : pad p 0=p := by
  rw [pad,zero_add,Nat.mod_eq_of_lt (by omega : p<2*p)]
  omega

theorem odd (h : Odd p) (n) : Odd (n+pad p n) := by
  rw [decomposed a n]
  exact h.add_even ((even_two.mul_right _).mul_right _)

theorem length (h : Odd p) {n} (k : Even n) :
    0<pad p n ∧ pad p n<2*p ∧ Odd (pad p n) := by
  have b := odd a h n
  rw [Nat.odd_iff] at b
  rw [Nat.even_iff] at k
  have t : pad p n ≤ 2*p := Nat.sub_le _ _
  rw [Nat.odd_iff]
  omega

end Holant.Framework.OddLift
