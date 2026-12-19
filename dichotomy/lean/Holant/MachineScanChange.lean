import Holant.MachineScanExchange

/-! Covariance under an arbitrary change of coordinates of a cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker

variable {X Y Z X' Y' Z' K : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [Fintype X'] [Fintype Y'] [Fintype Z'] [Field K] [DecidableEq X] [DecidableEq Y]
  [DecidableEq X'] [DecidableEq Y'] {U : Matrix X' X K} {V : Matrix X X' K}
  {Q : Matrix (X × X) (X × X) K}

omit [DecidableEq X] in
theorem sum_read (A B : Matrix (X × X) (X × X) K) (D : Matrix X X K) :
    readPair (A+B) D = readPair A D + readPair B D := by
  ext i j
  simp [readPair,add_mul,Finset.sum_add_distrib]

omit [DecidableEq X] [DecidableEq X'] in
theorem turn (D : Matrix X' X' K) (E : Matrix X X K) :
    trace (V * D * U * E) = trace (D * (U * E * V)) := by
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm V]
  simp only [Matrix.mul_assoc]

omit [DecidableEq X'] in
theorem read_move (D : Matrix X' X' K) :
    readPair ((U ⊗ₖ U) * Q * (V ⊗ₖ V)) D = U * readPair Q (V * D * U) * V := by
  induction Q using Matrix.induction_on' with
  | h_zero =>
    have hz {I : Type} [Fintype I] (W : Matrix I I K) : readPair 0 W = 0 := by
      ext; simp [readPair]
    simp [hz]
  | h_add _ _ a b => rw [Matrix.mul_add,Matrix.add_mul,sum_read,a,b,sum_read,
      Matrix.mul_add,Matrix.add_mul]
  | h_std_basis i j c =>
    rcases i with ⟨i,a⟩
    rcases j with ⟨j,b⟩
    rw [← mul_one c,← Matrix.single_kronecker_single,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,read_product,read_product,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.trace_mul_comm,← turn,Matrix.trace_mul_comm]

omit [DecidableEq X] in
theorem cancel (uv : U * V = 1) (D : Matrix X' X' K) :
    U * (V * D * U) * V = D := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,uv,Matrix.one_mul,Matrix.mul_assoc,uv,
    Matrix.mul_one]

theorem projection_move {A : Matrix X X K → Prop} {B : Matrix X' X' K → Prop}
    (uv : U * V = 1) (h : Projection A Q)
    (g : ∀ D, B (U * D * V) ↔ A D) :
    Projection B ((U ⊗ₖ U) * Q * (V ⊗ₖ V)) := by
  have l (N) : A (V * N * U) ↔ B N := by rw [← g,cancel uv]
  intro D N
  constructor
  · intro f
    have w : Fits A (V * D * U) (V * N * U) := by
      refine ⟨(l _).mpr f.1,fun E e => ?_⟩
      rw [turn,turn]
      exact f.2 _ ((g _).mpr e)
    rw [read_move,← (h _ _).mp w,cancel uv]
  · rintro rfl
    rw [read_move]
    have f := (h (V * D * U) _).mpr rfl
    refine ⟨(g _).mpr f.1,fun E e => ?_⟩
    rw [turn,f.2 _ ((l _).mpr e),turn,cancel uv]

end Holant.Oracle.Chart.Transfer
