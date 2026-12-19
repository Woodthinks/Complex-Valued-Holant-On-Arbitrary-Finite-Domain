import Holant.MachineRoutePoweredTrace

/-! A closed route can occupy a proper rectangular corner of the
physical spin space. The powered terminal moment only needs the
reciprocal identity on that smaller space. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix ClassicalSum.Cycle
open scoped Classical Kronecker

variable {X Y K : Type} [Field K] [Fintype X] [Fintype Y]

def between (U : Matrix X Y K) (V : Matrix Y X K) : Matrix (X × X) (Y × Y) K :=
  Matrix.of fun i j => U i.1 j.1 * V j.2 i.2

def embeddedMap (U : Matrix X Y K) (V : Matrix Y X K) (T : MapOn Y K) : MapOn X K :=
  between U V * T * between V U

omit [Fintype X] [Fintype Y] in
theorem regroup_between (U : Matrix X Y K) (V : Matrix Y X K) :
    (between (between U V) (between V U)).submatrix (regroup X) (regroup Y) =
      between (U ⊗ₖ U) (V ⊗ₖ V) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  change (U a e * V h d) * (V g c * U b f) = (U a e * U b f) * (V g c * V h d)
  ring

omit [Fintype X] in
theorem regroup_embeddedMap (U : Matrix X Y K) (V : Matrix Y X K) (T : MapOn (Y × Y) K) :
    regroupMap (embeddedMap (between U V) (between V U) T) =
      embeddedMap (U ⊗ₖ U) (V ⊗ₖ V) (regroupMap T) := by
  unfold regroupMap embeddedMap
  rw [← Matrix.submatrix_mul_equiv _ _ (regroup X) (regroup Y) (regroup X),
    ← Matrix.submatrix_mul_equiv _ _ (regroup X) (regroup Y) (regroup Y), regroup_between, regroup_between]

variable [DecidableEq Y]

theorem partialTrace_embeddedMap (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1)
    (T : MapOn Y K) : partialTrace (embeddedMap U V T) = Vᵀ * partialTrace T * Uᵀ := by
  have entry (x y i : X) : embeddedMap U V T (i,x) (i,y) =
      ∑ m, ∑ n, ∑ k, ∑ l, V m x * T (k,m) (l,n) * U y n * (V l i * U i k) := by
    simp only [embeddedMap,between,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.of_apply,Finset.sum_mul]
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
  simp only [Matrix.mul_apply,Matrix.transpose_apply,partialTrace,Matrix.of_apply,
    Finset.sum_mul,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have hc (l : Y) : (∑ i, V l i * U i k) = if l = k then 1 else 0 := by
    rw [← Matrix.mul_apply,h,Matrix.one_apply]
  simp only [← Finset.mul_sum,hc]
  simp

variable [DecidableEq X]

theorem gate_embeddedMap (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1)
    (T : MapOn Y K) {m : ℕ} (hm : 0 < m) : gate m (embeddedMap U V T) = gate m T := by
  have term : partialTrace (embeddedMap U V T) ^ m = Vᵀ * (partialTrace T ^ m) * Uᵀ := by
    rw [partialTrace_embeddedMap U V h]
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases zero : m = 0
      · subst m
        simp
      have step := ih (Nat.pos_of_ne_zero zero)
      rw [pow_succ,step,pow_succ,Matrix.mul_assoc _ Uᵀ,
        ← Matrix.mul_assoc Uᵀ,← Matrix.mul_assoc Uᵀ,← Matrix.transpose_mul,h,
        Matrix.transpose_one,Matrix.one_mul]
      simp only [Matrix.mul_assoc]
  rw [gate,gate,term,Matrix.trace_mul_comm,← Matrix.mul_assoc,← Matrix.transpose_mul,h,
    Matrix.transpose_one,Matrix.one_mul]

theorem powered_trace_in_corner (U : Matrix X Y K) (V : Matrix Y X K) (h : V * U = 1)
    (T : MapOn (Y × Y) K) {m : ℕ} (hm : 0 < m) :
    gate m (regroupMap (embeddedMap (between U V) (between V U) T)) = gate m (regroupMap T) := by
  rw [regroup_embeddedMap]
  exact gate_embeddedMap _ _ (by rw [← Matrix.mul_kronecker_mul,h,Matrix.one_kronecker_one]) _ hm

end Holant.Oracle.Chart.Transfer
