import Holant.MachineFitLift

/-! Linear certificates for the transported matrix algebra.

The proposed trace projection is tested on matrix units. Its range
has transport witnesses. Conversely every transported matrix can be
read out by a partial contraction with a fixed dual and an inverse on
the active image. Neither witness needs to be supplied to the solver. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Kronecker
variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Field K]
  [DecidableEq X] [DecidableEq Y] {P D : Matrix X X K}
  {Q : Matrix (X × X) (X × X) K} {F : Matrix (X × Y) Z K}



def firstTrace {O : Type} [CommRing O] (R : Matrix (X × Y) (X × Y) O) : Matrix X X O :=
  Matrix.of fun x y => ∑ i, R (x,i) (y,i)

def sample {O : Type} [CommRing O] (R : Matrix (X × Y) (X × Y) O)
    (T : Matrix X X O) (B : Matrix Y Y O) : Matrix X X O :=
  firstTrace (((1 : Matrix X X O) ⊗ₖ B) * R) * T

omit [DecidableEq X] in
theorem partial_action (D : Matrix X X K) (R : Matrix (X × Y) (X × Y) K) :
    firstTrace ((D ⊗ₖ (1 : Matrix Y Y K)) * R) = D * firstTrace R := by
  ext i j
  simp only [firstTrace,Matrix.of_apply,Matrix.mul_apply,Matrix.kronecker_apply,
    Fintype.sum_prod_type,Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq Y] in
theorem partial_second (E : Matrix Y Y K) (R : Matrix (X × Y) (X × Y) K) :
    firstTrace ((((1 : Matrix X X K) ⊗ₖ E) * R).submatrix
      (Equiv.prodComm _ _) (Equiv.prodComm _ _)) =
    E * firstTrace (R.submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)) := by
  ext i j
  simp only [firstTrace,Matrix.of_apply,Matrix.submatrix_apply,Equiv.prodComm_apply,Prod.swap_prod_mk,
    Matrix.mul_apply,Matrix.kronecker_apply,Fintype.sum_prod_type_right,Matrix.one_apply,
    ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
  rw [Finset.sum_comm]

omit [DecidableEq X] [DecidableEq Y] in
theorem read_add (Q : Matrix (X × X) (X × X) K) (D E : Matrix X X K) :
    readPair Q (D + E) = readPair Q D + readPair Q E := by
  ext x y
  simp only [readPair,Matrix.of_apply,Matrix.add_apply,mul_add,Finset.sum_add_distrib]

omit [DecidableEq X] [DecidableEq Y] in
theorem read_smul (Q : Matrix (X × X) (X × X) K) (c : K) (D : Matrix X X K) :
    readPair Q (c • D) = c • readPair Q D := by
  ext x y
  simp only [readPair,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [DecidableEq X] [DecidableEq Y] in
theorem read_zero (Q : Matrix (X × X) (X × X) K) : readPair Q 0 = 0 := by
  ext x y
  simp [readPair]

omit [DecidableEq Y] in
theorem symmetric (h : ∀ i j k l, Q (i,k) (j,l) = Q (k,i) (l,j)) (U V : Matrix X X K) :
    trace (readPair Q U * V) = trace (U * readPair Q V) := by
  induction U using Matrix.induction_on' with
  | h_zero => simp [read_zero]
  | h_add a b ha hb => rw [read_add,Matrix.add_mul,Matrix.add_mul,
      Matrix.trace_add,Matrix.trace_add,ha,hb]
  | h_std_basis i j c =>
    rw [← show c • Matrix.single i j (1 : K) = Matrix.single i j c by simp,
      read_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_smul]
    congr 1
    induction V using Matrix.induction_on' with
    | h_zero => simp [read_zero]
    | h_add a b ha hb => rw [read_add,Matrix.mul_add,Matrix.mul_add,
        Matrix.trace_add,Matrix.trace_add,ha,hb]
    | h_std_basis k l d =>
      rw [← show d • Matrix.single k l (1 : K) = Matrix.single k l d by simp,
        read_smul,Matrix.mul_smul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
        Matrix.trace_mul_comm, Matrix.trace_single_mul,Matrix.trace_single_mul,
        one_smul,one_smul,read_unit,read_unit,h]

omit [DecidableEq Y] in
theorem symm_condition {S : Matrix X X K → Prop} (h : Projection S Q) (i j k l : X) :
    Q (i,k) (j,l) = Q (k,i) (l,j) := by
  let D := Matrix.single l k (1 : K)
  let E := Matrix.single j i (1 : K)
  have a := (h D _).mpr rfl
  have b := (h E _).mpr rfl
  have c := a.2 _ b.1
  rw [Matrix.trace_mul_comm,b.2 _ a.1] at c
  simp only [D,E,Matrix.trace_single_mul,one_smul,read_unit] at c
  exact c

end Holant.Oracle.Chart.Transfer
