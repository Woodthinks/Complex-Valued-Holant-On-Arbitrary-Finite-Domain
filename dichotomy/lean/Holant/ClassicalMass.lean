import Holant.ChannelFlagScanRecover
import Holant.ClassicalGridSpectra
import Holant.ClassicalSiteWeight

/-!
# Uniform arithmetic of a nonnegative controlled table

An occupied entry of a block rank-one table is the product of its two
marginals divided by the mass of its connected block. This identity
turns bounded finite lists for the marginals into a bounded finite
list for all entries, without locating the blocks algorithmically.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Conditional Filtration.Spectra

variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [DecidableEq X] [DecidableEq Y] [DecidableEq I] [DecidableEq J]
  {E : I → Op X} {F : J → Op Y} {w : I → J → ℂ}
  {n : ℕ} {L K : Set ℂ}

def row (w : I → J → ℂ) (i : I) := ∑ j, w i j
def col (w : I → J → ℂ) (j : J) := ∑ i, w i j
def weight (w : I → J → ℂ) (j : J) := ∑ i, if w i j = 0 then 0 else row w i

omit [DecidableEq I] [DecidableEq J] in
theorem weight_pos (hp : ∀ i j, 0 ≤ w i j) {i : I} {j : J} (hw : w i j ≠ 0) :
    0 < weight w j := by
  have hr (a : I) : 0 ≤ row w a := Finset.sum_nonneg fun _ _ => hp _ _
  have hh : 0 < row w i :=
    Finset.sum_pos' (fun _ _ => hp _ _) ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hp _ _) hw.symm⟩
  refine Finset.sum_pos' (fun a _ => ?_) ⟨i,Finset.mem_univ _,?_⟩
  · split
    · exact le_rfl
    exact hr _
  rwa [ite_eq_right hw]

theorem ratio (he : Sectors E) (hf : Sectors F) (hp : ∀ i j, 0 ≤ w i j)
    (ht : Reader.Pass (Reader.controlled E F w)) {i : I} {j : J} (hw : w i j ≠ 0) :
    w i j = row w i * col w j * (weight w j)⁻¹ := by
  rw [← div_eq_mul_inv,eq_div_iff (weight_pos hp hw).ne',weight,col,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : w a j = 0
  · rw [ite_eq_left ha,ha,mul_zero,mul_zero]
  rw [ite_eq_right ha,row,row,Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => (minors he hf hp ht hw ha b).trans (mul_comm _ _)

def cross (n : ℕ) (L K : Set ℂ) :=
  insert 0 (Set.image2 (· * ·) (Set.image2 (· * ·) L K) (multipliers n L))

theorem cross_finite (hl : L.Finite) (hk : K.Finite) (n : ℕ) : (cross n L K).Finite :=
  (Set.Finite.image2 _ (Set.Finite.image2 _ hl hk) (multipliers_finite hl n)).insert _

theorem bounded (he : Sectors E) (hf : Sectors F) (hp : ∀ i j, 0 ≤ w i j)
    (ht : Reader.Pass (Reader.controlled E F w)) (hc : Fintype.card I ≤ n)
    (hl : ∀ i, row w i ∈ L) (hk : ∀ j, col w j ∈ K) (i : I) (j : J) :
    w i j ∈ cross n L K := by
  by_cases hw : w i j = 0
  · exact Or.inl hw
  rw [ratio he hf hp ht hw]
  refine Or.inr (Set.mem_image2_of_mem (Set.mem_image2_of_mem (hl i) (hk j)) ?_)
  refine ⟨weight w j,sum_mem (u := fun a => if w a j = 0 then 0 else row w a) ?_ hc,rfl⟩
  intro a
  split
  · exact Or.inl rfl
  exact Or.inr (hl a)

end Mass

end Holant.Pauli

