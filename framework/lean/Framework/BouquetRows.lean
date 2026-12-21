import Framework.BouquetProbe

/-! A necessary commutation equation for a weighted equality tensor.
Each block of the joint marginal has rank one. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Bouquet
open Marginal
variable {D : Type} [Fintype D] [DecidableEq D] (H : D → D → ℂ)

def T := rows (weighted H)
def zrow (i : D) (z : D × D) := if z.1=z.2 then H i z.1 else 0

omit [Fintype D] in
theorem entry (i j : D) (z : D × D) :
    T H i j z = if i=j then zrow H j z else 0 := by
  by_cases k : i=j
  · subst j; simp [T,rows,weighted,Cover.args,zrow]
  · simp [T,rows,weighted,Cover.args,k]

theorem joint_entry (i j : D) (z w : D × D) :
    joint (T H) i z j w =
      if i=j then zrow H i z * star (zrow H i w) else 0 := by
  rw [joint,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_]
  · rw [entry,entry,ite_eq_left rfl]
    by_cases n : i=j
    · subst j; simp
    rw [ite_eq_right n,ite_eq_right n,star_zero,mul_zero]
  intro v _ n
  rw [entry,ite_eq_right n,zero_mul]

def normRow (i : D) := ∑ j, H i j * star (H i j)
def overlap (i j : D) := ∑ k, star (H i k) * H j k

theorem left (i j : D) :
    first (T H) i j = if i=j then normRow H i else 0 := by
  unfold first
  by_cases h : i=j
  · subst j
    rw [Fintype.sum_prod_type,ite_eq_left rfl]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) ?_]
    · simp [joint_entry,zrow]
    intro b _ n
    simp [joint_entry,zrow,Ne.symm n]
  simp [joint_entry,h]

theorem right (z w : D × D) :
    second (T H) z w = ∑ i, zrow H i z * star (zrow H i w) := by
  simp [second,joint_entry]

theorem prod_row (i j : D) :
    (∑ z, star (zrow H i z) * zrow H j z) = overlap H i j := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) ?_]
  · simp [zrow]
  intro b _ n; simp [zrow,Ne.symm n]

theorem necessary_lhs (i a b : D) :
    lhs (T H) i (a,a) i (b,b) =
      normRow H i * H i a * ∑ j, overlap H i j * star (H j b) := by
  rw [lhs,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_]
  · simp only [left,joint_entry,right,↓reduceIte,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← prod_row,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [zrow,↓reduceIte]
    ring
  intro j _ n; simp [left,Ne.symm n]

theorem necessary_rhs (i a b : D) :
    rhs (T H) i (a,a) i (b,b) =
      (∑ j, H j a * overlap H j i) * star (H i b) * normRow H i := by
  rw [rhs,Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_]
  · simp only [left,joint_entry,right,↓reduceIte,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← prod_row,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [zrow,↓reduceIte]
    ring
  intro j _ n; simp [left,n]

end Holant.Framework.Bouquet
