import Holant.MachineScanChange

/-! Covariance of supported transport and of the interpolation filter. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker

variable {X Y Z X' Y' Z' K : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype X'] [Fintype Y'] [Fintype Z'] [Field K] [DecidableEq X] [DecidableEq Y]
  [DecidableEq X'] [DecidableEq Y'] {U : Matrix X' X K} {V : Matrix X X' K}
  {Q : Matrix (X × X) (X × X) K}

omit [DecidableEq X'] in
theorem combine (vu : V * U = 1) (D E : Matrix X X K) :
    U * D * V * (U * E * V) = U * (D * E) * V := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (U * D),vu,Matrix.mul_one,
    Matrix.mul_assoc U D]

theorem pushed [DecidableEq Z] {S : Matrix Y' Y K} {T : Matrix Y Y' K}
    {A : Matrix Z Z' K} {B : Matrix Z' Z K}
    {F : Matrix (X × Y) Z K} {P : Matrix X X K}
    (uv : U * V = 1) (vu : V * U = 1) (st : S * T = 1) (ts : T * S = 1)
    (ab : A * B = 1) (h : Projection (Supported F P) Q) :
    Projection (Supported ((U ⊗ₖ S) * F * A) (U * P * V)) ((U ⊗ₖ U) * Q * (V ⊗ₖ V)) := by
  refine projection_move uv h (fun D => ?_)
  rw [Supported,Supported,Pushed.equivalent uv vu st ts ab,combine vu]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun e => by simpa only [cancel vu] using congrArg (fun N => V * N * U) e,
    fun e => by rw [e]⟩

open Multiplicity

omit [DecidableEq X'] in
theorem filter_move (vu : V * U = 1) (M : Matrix X X K) (b : ℕ) (l : List ℕ) :
    Multiplicity.filter (U * M * V) b l = U * Multiplicity.filter M b l * V := by
  induction l with
  | nil => rfl
  | cons c s ih =>
    rw [Multiplicity.filter,Multiplicity.filter,ih,combine vu,combine vu]
    simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sub,Matrix.sub_mul]

omit [DecidableEq X'] in
theorem recover_move (vu : V * U = 1) (M : Matrix X X K) (d : ℕ) :
    recover d (U * M * V) = U * recover d M * V := by
  simp only [recover,filter_move vu,Matrix.mul_sum,Matrix.sum_mul,Matrix.smul_mul,
    Matrix.mul_smul]

end Holant.Oracle.Chart.Transfer
