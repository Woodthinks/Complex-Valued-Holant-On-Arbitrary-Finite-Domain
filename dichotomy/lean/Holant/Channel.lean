import Holant.Marginal
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Ring

/-!
# A channel from a positive two-bundle marginal

The second marginal is transposed when it acts on the conjugate bundle.
The contraction and its adjoint are represented by explicit Kraus matrices.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

abbrev Op (X : Type) := Matrix X X ℂ

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]

/-- A normalized state in the ordinary matrix order. -/
structure Density (X Y : Type) [Fintype X] [Fintype Y] where
  matrix : Op (X × Y)
  positive : matrix.PosSemidef
  normalized : trace matrix = 1

def left (R : Op (X × Y)) : Op X := Matrix.of fun i j => ∑ a, R (i,a) (j,a)
def right (R : Op (X × Y)) : Op Y := Matrix.of fun a b => ∑ i, R (i,a) (i,b)

theorem left_trace (R : Op (X × Y)) : trace (left R) = trace R := by
  simp only [left, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fintype.sum_prod_type]

theorem right_trace (R : Op (X × Y)) : trace (right R) = trace R := by
  simp only [right, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

/-- The uniform convention is input on the right, output on the left. -/
def applyK (V : K → Matrix X Y ℂ) (B : Op Y) : Op X :=
  ∑ k, V k * B * (V k)ᴴ

def adj (V : K → Matrix X Y ℂ) : K → Matrix Y X ℂ := fun k => (V k)ᴴ

omit [Fintype X] [Fintype Y] [Fintype K] in
@[simp] theorem adj_adj (V : K → Matrix X Y ℂ) : adj (adj V) = V := by
  funext k
  simp [adj]

omit [Fintype X] in
theorem applyK_add (V : K → Matrix X Y ℂ) (B C : Op Y) :
    applyK V (B+C) = applyK V B + applyK V C := by
  simp only [applyK, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

omit [Fintype X] in
theorem applyK_sub (V : K → Matrix X Y ℂ) (B C : Op Y) :
    applyK V (B-C) = applyK V B - applyK V C := by
  simp only [applyK, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

omit [Fintype X] in
theorem applyK_smul (V : K → Matrix X Y ℂ) (c : ℂ) (B : Op Y) :
    applyK V (c • B) = c • applyK V B := by
  simp only [applyK, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype X] in
@[simp] theorem applyK_zero (V : K → Matrix X Y ℂ) : applyK V 0 = 0 := by
  simp [applyK]

omit [Fintype X] in
theorem applyK_star (V : K → Matrix X Y ℂ) (B : Op Y) :
    applyK V Bᴴ = (applyK V B)ᴴ := by
  simp only [applyK, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem applyK_pos (V : K → Matrix X Y ℂ) {B : Op Y} (h : B.PosSemidef) :
    (applyK V B).PosSemidef := by
  exact Matrix.posSemidef_sum _ fun k _ => h.mul_mul_conjTranspose_same (V k)

theorem applyK_trace (V : K → Matrix X Y ℂ) (A : Op X) (B : Op Y) :
    trace (A * applyK V B) = trace (applyK (adj V) A * B) := by
  simp only [applyK, adj, Matrix.conjTranspose_conjTranspose, Matrix.mul_sum,
    Matrix.sum_mul, Matrix.trace_sum]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- Choi matrix as a Gram factorization. -/
def choi (V : K → Matrix X Y ℂ) : Op (X × Y) :=
  Matrix.of fun p q => ∑ k, V k p.1 p.2 * star (V k q.1 q.2)

theorem choi_pos (V : K → Matrix X Y ℂ) : (choi V).PosSemidef := by
  let A : Matrix (X × Y) K ℂ := Matrix.of fun p k => V k p.1 p.2
  exact Matrix.posSemidef_self_mul_conjTranspose A

theorem exists_choi {R : Op (X × Y)} (hR : R.PosSemidef) :
    ∃ V : X × Y → Matrix X Y ℂ, choi V = R := by
  classical
  let A := CFC.sqrt R
  have ha : Aᴴ = A := (CFC.sqrt_nonneg R).posSemidef.isHermitian
  refine ⟨fun k => Matrix.of fun i j => A (i,j) k, ?_⟩
  change A * Aᴴ = R
  rw [ha]
  exact CFC.sqrt_mul_sqrt_self R hR.nonneg

/-- Entrywise formula for T(B) obtained by contracting R with the transpose of B. -/
def contraction (R : Op (X × Y)) (B : Op Y) : Op X :=
  Matrix.of fun i j => ∑ b, ∑ a, R (i,a) (j,b) * B a b

omit [Fintype X] in
theorem contraction_choi (V : K → Matrix X Y ℂ) (B : Op Y) :
    contraction (choi V) B = applyK V B := by
  ext i j
  simp only [contraction, choi, Matrix.of_apply, applyK, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k b => ∑ a, V k i a * B a b * star (V k j b))]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro a _
  ring

omit [Fintype X] in
theorem left_choi [DecidableEq Y] (V : K → Matrix X Y ℂ) :
    left (choi V) = applyK V 1 := by
  rw [← contraction_choi]
  ext i j
  simp [contraction, left, Matrix.one_apply]

omit [Fintype Y] in
theorem right_choi [DecidableEq X] (V : K → Matrix X Y ℂ) :
    (right (choi V))ᵀ = applyK (adj V) 1 := by
  rw [← left_choi]
  ext a b
  simp only [right, left, choi, adj, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.conjTranspose_apply, star_star]
  simp only [mul_comm]

theorem left_pos {R : Op (X × Y)} (hR : R.PosSemidef) : (left R).PosSemidef := by
  classical
  obtain ⟨V, rfl⟩ := exists_choi hR
  rw [left_choi]
  exact applyK_pos V Matrix.PosSemidef.one

theorem right_pos {R : Op (X × Y)} (hR : R.PosSemidef) : (right R).PosSemidef := by
  classical
  obtain ⟨V, rfl⟩ := exists_choi hR
  rw [← Matrix.posSemidef_transpose_iff, right_choi]
  exact applyK_pos _ Matrix.PosSemidef.one

/-- The marginal in the ordinary three-bundle identity is a Choi matrix,
with the traced-out index supplying the Kraus index. -/
def ofTensor (t : Marginal.Tensor K X Y) : K → Matrix X Y ℂ :=
  fun k => Matrix.of (t k)

omit [Fintype X] [Fintype Y] in
theorem joint_choi (t : Marginal.Tensor K X Y) (x : X) (y : Y) (i : X) (j : Y) :
    choi (ofTensor t) (x,y) (i,j) = Marginal.joint t x y i j := rfl

omit [Fintype X] in
theorem first_left (t : Marginal.Tensor K X Y) (x i : X) :
    left (choi (ofTensor t)) x i = Marginal.first t x i := rfl

omit [Fintype Y] in
theorem second_right (t : Marginal.Tensor K X Y) (y j : Y) :
    right (choi (ofTensor t)) y j = Marginal.second t y j := rfl

/-- The coordinate version of the marginal polynomial, for any joint operator. -/
def Passes (R : Op (X × Y)) : Prop :=
  ∀ x y i j,
    (∑ u, ∑ v, left R x u * R (u,y) (i,v) * right R v j) =
      ∑ u, ∑ v, right R y v * R (x,v) (u,j) * left R u i

theorem passes_choi_iff (t : Marginal.Tensor K X Y) :
    Passes (choi (ofTensor t)) ↔ Marginal.Pass t := Iff.rfl

open scoped Kronecker in
theorem passes_iff [DecidableEq X] [DecidableEq Y] (R : Op (X × Y)) :
    Passes R ↔ (left R ⊗ₖ (1 : Op Y)) * R * ((1 : Op X) ⊗ₖ right R) =
      ((1 : Op X) ⊗ₖ right R) * R * (left R ⊗ₖ (1 : Op Y)) := by
  have hl (x : X) (y : Y) (i : X) (j : Y) :
      ((left R ⊗ₖ (1 : Op Y)) * R * ((1 : Op X) ⊗ₖ right R)) (x,y) (i,j) =
        ∑ u, ∑ v, left R x u * R (u,y) (i,v) * right R v j := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, mul_ite, ite_mul]
    rw [Finset.sum_comm]
  have hr (x : X) (y : Y) (i : X) (j : Y) :
      (((1 : Op X) ⊗ₖ right R) * R * (left R ⊗ₖ (1 : Op Y))) (x,y) (i,j) =
        ∑ u, ∑ v, right R y v * R (x,v) (u,j) * left R u i := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul, mul_ite, ite_mul]
  constructor
  · intro h
    ext ⟨x,y⟩ ⟨i,j⟩
    rw [hl, hr]
    exact h x y i j
  · intro h x y i j
    rw [← hl, ← hr, h]

end Holant.Channel
