import Holant.ClassicalRoutePrimalLifts
import Holant.ClassicalRouteSlotReduction
import Holant.ClassicalRouteTransferLift

/-! A unit pivot recovers the two reciprocal factors up to a common
scalar from the integral conjugation tensor. No representative of a
projective line needs to be integral before choosing this pivot. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {X K : Type} [Field K] [Fintype X] [DecidableEq X] [Nonempty X]
  {ν : Descent.Place K} {M N : Matrix X X ℂ}

theorem Along.split_conjugation {R : MapOn X K}
    (h : Along ν (C M N) R) (right : M * N = 1) :
    ∃ c : ℂ,c ≠ 0 ∧ ∃ P Q : Matrix X X K,
      Along ν (c • M) P ∧ Along ν (c⁻¹ • N) Q := by
  obtain ⟨A,read,rfl⟩ := h
  let i : X := Classical.arbitrary X
  have entry (a b c d : X) : ν.A.subtype (A (a,d) (b,c)) = M a b * N c d :=
    congrFun (congrFun read (a,d)) (b,c)
  have total : ∑ j,A (i,i) (j,j) = 1 := by
    apply Subtype.val_injective
    change ν.A.subtype (∑ j,A (i,i) (j,j)) = ν.A.subtype 1
    rw [map_sum,map_one]
    simp only [entry]
    rw [← Matrix.mul_apply,right,Matrix.one_apply_eq]
  have one : ∑ j,ν.reduce (A (i,i) (j,j)) = 1 := by rw [← map_sum,total,map_one]
  obtain ⟨j,_,live⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  let B : Matrix X X ν.A := Matrix.of fun u v => A (u,i) (v,j)
  let F : Matrix X X ν.A := Matrix.of fun u v => A (i,v) (j,u)
  have primal : Along ν (N j i • M) (B.map ν.reduce) := by
    refine ⟨B,?_,rfl⟩
    ext u v
    exact (entry u v j i).trans (mul_comm _ _)
  have dual : Along ν (M i j • N) (F.map ν.reduce) := by
    refine ⟨F,?_,rfl⟩
    ext u v
    exact entry i j u v
  have pivot : Scalar ν (M i j * N j i) (ν.reduce (A (i,i) (j,j))) :=
    ⟨A (i,i) (j,j),entry i j j i,rfl⟩
  have nz := pivot.source_ne live
  have turn := dual.smul (pivot.inv live)
  rw [smul_smul,_root_.mul_inv_rev, mul_assoc,inv_mul_cancel₀ (left_ne_zero_of_mul nz),mul_one] at turn
  exact ⟨N j i,right_ne_zero_of_mul nz,_,_,primal,turn⟩

theorem Along.single_of_double {R : MapOn (X × X) K}
    (h : Along ν (C (C M N) (C N M)) R) (right : M * N = 1) :
    ∃ S : MapOn X K,Along ν (C M N) S := by
  let i : X := Classical.arbitrary X
  let sel (j : X) (x : X × X) := (x,(j,j))
  have lift := Along.sum (fun j : X => h.submatrix (sel i) (sel j))
  have split : (∑ j : X,(C (C M N) (C N M)).submatrix (sel i) (sel j)) = C M N := by
    ext u v
    rw [Matrix.sum_apply]
    change ∑ j : X,(C M N) u v * (N j i * M i j) = (C M N) u v
    simp_rw [mul_comm (N _ i)]
    rw [← Finset.mul_sum,← Matrix.mul_apply,right,Matrix.one_apply_eq,mul_one]
  rw [split] at lift
  exact ⟨_,lift⟩

end Holant.Oracle.Chart.Transfer
