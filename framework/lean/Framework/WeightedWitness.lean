import Framework.BouquetRows
import Mathlib.Tactic.Positivity

/-! A failed directed test in every dimension with at least two
distinguishable colors. Repeated colors allow passive multiplicities. -/
set_option autoImplicit false
set_option maxHeartbeats 780000
noncomputable section
namespace Holant.Framework.Bouquet
open _root_.Holant.Directed
variable {D Y : Type} [DecidableEq Y] (π : D → Y)

def h (i j : D) : ℕ := if π i=π j then 2 else 1
def H (i j : D) : ℂ := h π i j

variable [Fintype D]
def dot (i j : D) := ∑ k, h π i k * h π j k

theorem dot_pos (i j : D) : 0 < dot π i j := by
  have le : h π i i * h π j i ≤ dot π i j :=
    Finset.single_le_sum (f := fun k => h π i k*h π j k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  apply lt_of_lt_of_le _ le
  unfold h
  split_ifs <;> decide

theorem dot_symm (i j : D) : dot π j i = dot π i j :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem gap {i b : D} (n : π i ≠ π b) :
    (∑ j, h π j i * dot π j i) < 2 * ∑ j, dot π i j * h π j b := by
  rw [Finset.mul_sum]
  apply Finset.sum_lt_sum
  · intro j _
    rw [dot_symm π i j,mul_comm (h π j i),mul_left_comm]
    apply Nat.mul_le_mul_left
    unfold h
    split_ifs <;> decide
  exact ⟨b,Finset.mem_univ _,by
    rw [dot_symm π i b,mul_comm (h π b i),mul_left_comm]
    refine Nat.mul_lt_mul_of_pos_left ?_ (dot_pos _ _ _)
    simp [h,Ne.symm n]⟩

theorem overlap_eq (i j : D) : overlap (H π) i j=(dot π i j : ℂ) := by
  simp [overlap,H,dot]

theorem norm_eq (i : D) : normRow (H π) i=(dot π i i : ℂ) := by
  simp [normRow,H,dot]

variable [DecidableEq D]

theorem fails {i b : D} (n : π i ≠ π b) : ¬PassesBase (weighted (H π)) := by
  intro p
  have t : weighted (H π) ≠ 0 := fun g => by
    have e := congrFun g (fun _ => i)
    norm_num [weighted,H,h] at e
  have r := necessary _ (balanced _) t p i (i,i) i (b,b)
  change Marginal.lhs (T (H π)) i _ i _ = Marginal.rhs (T (H π)) i _ i _ at r
  rw [necessary_lhs,necessary_rhs,norm_eq] at r
  have u : H π i i=2 := by norm_num [H,h]
  have v : H π i b=1 := by norm_num [H,h,n]
  rw [u,v,star_one,mul_one,mul_comm _ (dot π i i : ℂ),mul_assoc] at r
  have z := mul_left_cancel₀ (Nat.cast_ne_zero (R := ℂ) |>.mpr (dot_pos π i i).ne') r
  have k : ((2 * ∑ j, dot π i j*h π j b : ℕ) : ℂ) =
      ((∑ j, h π j i*dot π j i : ℕ) : ℂ) := by simpa [H,overlap_eq] using z
  exact (gap π n).ne (Nat.cast_injective (R := ℂ) k.symm)

end Holant.Framework.Bouquet
