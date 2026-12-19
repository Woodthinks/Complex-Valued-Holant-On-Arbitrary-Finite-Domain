import Holant.MachineRoutePoweredEmbedding

/-! A closed history that names distinct terminal spin blocks has no
regrouped partial trace. Rectangular frames need only be orthogonal
across the two ends of the history. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle
open scoped Classical Kronecker

variable {X Y Z K : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]

theorem partialTrace_off_diagonal (U : Matrix X Y K) (V : Matrix Y X K)
    (W : Matrix X Z K) (Q : Matrix Z X K) (h : Q * U = 0)
    (T : Matrix (Y × Y) (Z × Z) K) : partialTrace (between U V * T * between Q W) = 0 := by
  have entry (x y i : X) : (between U V * T * between Q W) (i,x) (i,y) =
      ∑ m, ∑ n, ∑ k, ∑ l, V m x * T (k,m) (l,n) * W y n * (Q l i * U i k) := by
    simp only [between,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply,Finset.sum_mul]
    rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,n,2,l]
      rw [Finset.sum_comm]
    conv_lhs =>
      enter [2,n]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext x y
  rw [partialTrace,Matrix.of_apply]
  simp only [entry]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hz : (∑ i, Q l i * U i k) = 0 := by rw [← Matrix.mul_apply,h]; rfl
  rw [← Finset.mul_sum,hz,mul_zero]

theorem regroup_partialTrace_off_diagonal (U : Matrix X Y K) (V : Matrix Y X K)
    (W : Matrix X Z K) (Q : Matrix Z X K) (h : Q * U = 0)
    (T : Matrix ((Y × Y) × (Y × Y)) ((Z × Z) × (Z × Z)) K) :
    partialTrace (regroupMap (between (between U V) (between V U) * T *
      between (between Q W) (between W Q))) = 0 := by
  unfold regroupMap
  rw [← Matrix.submatrix_mul_equiv _ _ (regroup X) (regroup Z) (regroup X),
    ← Matrix.submatrix_mul_equiv _ _ (regroup X) (regroup Y) (regroup Z),regroup_between,regroup_between]
  exact partialTrace_off_diagonal _ _ _ _ (by rw [← Matrix.mul_kronecker_mul,h,Matrix.zero_kronecker]) _

theorem cross_frame_zero [DecidableEq Y] [DecidableEq Z] (U : Matrix X Y K) (V : Matrix Y X K)
    (W : Matrix X Z K) (Q : Matrix Z X K) (hy : V * U = 1) (hz : Q * W = 1)
    (orth : (W * Q) * (U * V) = 0) : Q * U = 0 := by
  calc
    Q * U = ((Q * W) * (Q * U)) * (V * U) := by rw [hy,hz,Matrix.one_mul,Matrix.mul_one]
    _ = Q * ((W * Q) * (U * V)) * U := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [orth,Matrix.mul_zero,Matrix.zero_mul]

end Holant.Oracle.Chart.Transfer
