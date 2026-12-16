import Holant.TableAccess
import Holant.Leverrier

/-! Additive bit bounds for integral matrix recurrences. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle
open Holant.Leverrier
open Holant.Reconstruction
variable {A : Type} [CommRing A] {d : ℕ} {B : Frame d A}

theorem width_sum {n k : ℕ} (v : Fin n → A)
    (h : ∀ i, width B (v i) ≤ k) : width B (∑ i, v i) ≤ n+k := by
  have a : mass B (∑ i, v i) ≤ ∑ i, mass B (v i) := by
    apply Int.ofNat_le.mp
    simp only [Nat.cast_sum,mass_val]
    exact weight_sum B v
  have b : (∑ i, mass B (v i)) ≤ n * 2^k := by
    simpa using (Finset.sum_le_card_nsmul _ _ (2^k : ℕ)
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
        (Binary.bound (mass B (v i)) k (h i)).le))
  rw [width,Nat.size_eq_bits_len,Nat.size_le,pow_add]
  exact (a.trans b).trans_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity))

theorem width_sub {k : ℕ} (u v : A) (hu : width B u ≤ k) (hv : width B v ≤ k) :
    width B (u - v) ≤ 2+k := by
  let w : Fin 2 → A := ![u, -v]
  have hw : ∀ i, width B (w i) ≤ k := by
    intro i
    fin_cases i
    · exact hu
    · change width B (-v) ≤ k
      simpa [width,mass,weight] using hv
  simpa [w,Fin.sum_univ_two,sub_eq_add_neg] using width_sum w hw

theorem width_smul (k : ℕ) (u : A) : width B ((k:A) * u) ≤ k + width B u := by
  rw [← nsmul_eq_mul,width,mass_multiple]
  exact (Binary.size_mul _ _).trans (Nat.add_le_add_right
    (by rw [Nat.size_eq_bits_len,Nat.size_le]; exact Nat.lt_two_pow_self) _)

theorem width_zero (B : Frame d A) : width B 0 = 0 := by simp [width,mass,weight]

abbrev Fits {m : ℕ} (B : Frame d A) (M : Matrix (Fin m) (Fin m) A) (k : ℕ) :=
  ∀ i j, width B (M i j) ≤ k

namespace Fits
variable {n k l : ℕ} {M N : Matrix (Fin n) (Fin n) A}

theorem mono (h : Fits B M k) (e : k ≤ l) : Fits B M l :=
  fun i j => (h i j).trans e

theorem unit (B : Frame d A) (n : ℕ) : Fits (m := n) B 1 (width B 1) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact le_rfl
  · rw [width_zero]; exact Nat.zero_le _

theorem mul (h : Fits B M k) (g : Fits B N l) :
    Fits B (M * N) (n+(k+l+(scale B).bits.length)) := by
  intro i j
  rw [Matrix.mul_apply]
  apply width_sum
  intro t
  exact (width_mul B _ _).trans (Nat.add_le_add_right (Nat.add_le_add (h i t) (g t j)) _)

theorem trace (h : Fits B M k) : width B (Matrix.trace M) ≤ n+k :=
  width_sum (fun i => M i i) (fun i => h i i)

theorem pow (h : Fits B M k) (r : ℕ) :
    Fits B (M^r) (width B 1 + r * (n+k+(scale B).bits.length)) := by
  induction r with
  | zero => simpa using unit B n
  | succ r ih =>
    rw [pow_succ,Nat.succ_mul]
    exact (ih.mul h).mono (by omega)

theorem stages (h : Fits B M k) (r : ℕ) (hr : r ≤ n) :
    Fits B (stage M r) (width B 1 + r * (2*n+k+(scale B).bits.length+2)) := by
  induction r with
  | zero => simpa [stage] using unit B n
  | succ r ih =>
    have p := h.mul (ih (by omega))
    intro i j
    rw [stage,Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,
      smul_eq_mul,Nat.succ_mul]
    refine (width_sub (B := B) (k := n+(n+(k+(width B 1 +
      r * (2*n+k+(scale B).bits.length+2))+(scale B).bits.length))) _ _ ?_ ?_).trans (by omega)
    · rw [Matrix.one_apply]
      split
      · rw [mul_one]; exact p.trace
      · rw [mul_zero,width_zero]; exact Nat.zero_le _
    · exact (width_smul _ _).trans (Nat.add_le_add hr (p i j))

theorem length (h : Fits B M k) :
    (serialize B M).length ≤ n * (2*(n*(2*(d*(2*(3*k+1)+1))+1))+1) := by
  apply vector_size
  intro i
  apply vector_size
  intro j
  exact (write_length _ _).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h i j)) _)) _))

end Fits
end Holant.Oracle
