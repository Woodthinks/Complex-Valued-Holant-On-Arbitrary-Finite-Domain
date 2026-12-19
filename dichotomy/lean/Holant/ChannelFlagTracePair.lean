import Holant.ChannelFlagRowsAvailable

/-!
# Two trace functionals on a physical edge

The transpose at a head is built into the definition of the column
density. Both actions then use the same trace pairing.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Many.Restart

open Matrix Finset Pauli Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    {A : Bundle C} {S : Set (Gate A D)} {T U : Many.Op C D}

omit [Fintype D] in
theorem slot_adj (a : C) (M : Gauge.M D) :
    (slot a M)ᴴ = slot a Mᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply,slot_apply,star_mul,star_prod]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun _ _ => by simp [Matrix.one_apply,eq_comm]

variable [Nonempty D]

theorem row_single (a : C) (T : Many.Op C D) (i j : D) :
    pair T (slot a (single i j 1) * T) = row T a j i := by
  have h : star (row T a i j) = row T a j i := Matrix.ext_iff.mpr (row_pos T a).isHermitian.eq j i
  rw [← h,row,Select.one_formula,← separate.sum_comp,Fintype.sum_prod_type]
  simp only [pair,slot_left,mul_ite,mul_zero,separate_left,star_sum,apply_ite star,
    star_mul,star_star,star_zero]
  simp only [flat,separate,Equiv.coe_fn_mk,Bool.false_eq_true,
    ite_false,ite_true,mul_comm (star _)]

theorem col_single (a : C) (T : Many.Op C D) (i j : D) :
    pair T (T * slot a (single i j 1)) = col T a j i := by
  have h : star (col T a i j) = col T a j i := Matrix.ext_iff.mpr (col_pos T a).isHermitian.eq j i
  rw [← h,col,Matrix.transpose_apply,Select.one_formula,← separate.sum_comp,Fintype.sum_prod_type]
  simp only [pair,slot_right,mul_ite,mul_zero,separate_right,star_sum,apply_ite star,
    star_mul,star_star,star_zero]
  simp only [flat,separate,Equiv.coe_fn_mk,Bool.false_eq_true,
    ite_false,ite_true,mul_comm (star _)]

theorem row_pair (a : C) (T : Many.Op C D) (N : Gauge.M D) :
    pair T (slot a N * T) = trace (N * row T a) := by
  change pair T (localMap a N * T) = _
  refine Matrix.induction_on' N ?_ ?_ ?_
  · simp [pair]
  · intro P Q hp hq
    rw [map_add,add_mul,add_mul,pair_add,hp,hq,trace_add]
  · intro i j z
    have he : single i j z = z • single i j (1:ℂ) := by simp [smul_single]
    rw [trace_single_mul,he,map_smul,smul_mul_assoc,pair_smul]
    exact congrArg (z * ·) (row_single a T i j)

theorem col_pair (a : C) (T : Many.Op C D) (N : Gauge.M D) :
    pair T (T * slot a N) = trace (N * col T a) := by
  change pair T (T * localMap a N) = _
  refine Matrix.induction_on' N ?_ ?_ ?_
  · simp [pair]
  · intro P Q hp hq
    rw [map_add,mul_add,add_mul,pair_add,hp,hq,trace_add]
  · intro i j z
    have he : single i j z = z • single i j (1:ℂ) := by simp [smul_single]
    rw [trace_single_mul,he,map_smul,mul_smul_comm,pair_smul]
    exact congrArg (z * ·) (col_single a T i j)

theorem equal_balanced (h : ∀ a, row T a = col T a) : Balanced T := by
  intro a M
  rw [stress,pair_eq,mul_sub,trace_sub,← pair_eq,← pair_eq,row_pair,col_pair,h,sub_self]

end Holant.Many.Restart