import Holant.MachineScanArrayMove

/-! Transport of a scan certificate to the actual gauge on a local
tensor, including an arbitrary nonzero rescaling. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [Field K]


variable {X' Y' R' : Type} [Fintype X'] [DecidableEq X']
  {U : Matrix X' X K} {Q A B : Matrix (Pair X) (Pair X) K}
  {Q' A' B' : Matrix (Pair X') (Pair X') K}

variable [Fintype Y] [Fintype R] [Fintype Y'] [Fintype R']
   [DecidableEq Y] [DecidableEq R] [DecidableEq Y']
   {V : Matrix X X' K} {L : Matrix Y' Y K} {L' : Matrix Y Y' K}
   {N : Matrix R' R K} {N' : Matrix R R' K}
   {e : X ≃ Y × R} {e' : X' ≃ Y' × R'} {d : ℕ} {f : X → K}
   {P : Matrix Y Y K} {W : Matrix (Pair Y) (Pair Y) K}

theorem transport (g : Observed d (array e Q A B f) P W)
    (uv : U * V = 1) (vu : V * U = 1)
    (ll : L * L' = 1) (ll' : L' * L = 1) (nn : N' * N = 1)
    (l : U.submatrix e'.symm e.symm = L ⊗ₖ N)
    (h : Q' * (U ⊗ₖ U) = (U ⊗ₖ U) * Q)
    (a : A' * (U ⊗ₖ U) = (U ⊗ₖ U) * A) (b : B' * (U ⊗ₖ U) = (U ⊗ₖ U) * B)
    {c : K} (hc : c ≠ 0) :
    Observed d (array e' Q' A' B' (c • (U *ᵥ f))) (L * P * L')
      ((L ⊗ₖ L) * W * (L' ⊗ₖ L')) := by
  have r : (U ⊗ₖ U) * (V ⊗ₖ V) = 1 := by
    rw [← Matrix.mul_kronecker_mul,uv,Matrix.one_kronecker_one]
  have t : (V ⊗ₖ V) * (U ⊗ₖ U) = 1 := by
    rw [← Matrix.mul_kronecker_mul,vu,Matrix.one_kronecker_one]
  have z : ((N ⊗ₖ U)ᵀ ⊗ₖ blanks V) * ((N' ⊗ₖ V)ᵀ ⊗ₖ blanks U) = 1 := by
    rw [← Matrix.mul_kronecker_mul,← Matrix.transpose_mul,
      ← Matrix.mul_kronecker_mul,nn,vu,Matrix.one_kronecker_one,Matrix.transpose_one]
    simp only [blanks,← Matrix.mul_kronecker_mul,vu,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [array_scale,array_move e e' uv l h a b]
  exact (g.move ll ll' r t z).scale hc

end Holant.Oracle.Chart.Purify
