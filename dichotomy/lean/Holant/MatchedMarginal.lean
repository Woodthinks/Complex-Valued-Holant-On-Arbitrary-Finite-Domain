import Holant.Matched

/-!
# Marginal identities for matched states

The spectator traces collapse one Kraus index by normalization. On each
matrix unit pair the two sides of the unnormalized test have identical
coefficients. The proof works in the ambient tensor product, with arbitrary
zero eigenspaces on either side.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

omit [Fintype X] in
theorem left_sum (f : K → Op (X × Y)) :
    left (∑ k, f k) = ∑ k, left (f k) := by
  ext x y
  simp only [left, Matrix.of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype Y] in
theorem right_sum (f : K → Op (X × Y)) :
    right (∑ k, f k) = ∑ k, right (f k) := by
  ext x y
  simp only [right, Matrix.of_apply, Matrix.sum_apply]
  rw [Finset.sum_comm]

omit [Fintype X] in
theorem left_smul (z : ℂ) (A : Op (X × Y)) :
    left (z • A) = z • left A := by
  ext x y
  simp only [left, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]

omit [Fintype Y] in
theorem right_smul (z : ℂ) (A : Op (X × Y)) :
    right (z • A) = z • right A := by
  ext x y
  simp only [right, Matrix.of_apply, Matrix.smul_apply, Finset.smul_sum]

omit [Fintype X] in
theorem left_tensor (A : Op X) (B : Op Y) : left (A ⊗ₖ B) = trace B • A := by
  ext x y
  simp only [left, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, smul_eq_mul, ← Finset.mul_sum, mul_comm]

omit [Fintype Y] in
theorem right_tensor (A : Op X) (B : Op Y) : right (A ⊗ₖ B) = trace A • B := by
  ext x y
  simp only [right, Matrix.of_apply, Matrix.trace, Matrix.diag_apply, Matrix.smul_apply,
    Matrix.kronecker_apply, smul_eq_mul, Finset.sum_mul]

namespace Blocks
variable (M : Blocks X Y)

theorem left_pair (i : Fin M.n) (b : M.B i) (c : M.C i) (a d : M.A i) :
    left (M.pair i b c a d) = if a = d then M.L.unit ⟨i,a,b⟩ ⟨i,d,b⟩ else 0 := by
  simp [pair, left_tensor, Frame.unit_trace, ite_smul]

theorem right_pair (i : Fin M.n) (b : M.B i) (c : M.C i) (a d : M.A i) :
    right (M.pair i b c a d) = if a = d then M.R.unit ⟨i,a,c⟩ ⟨i,d,c⟩ else 0 := by
  simp [pair, right_tensor, Frame.unit_trace, ite_smul]

theorem left_pair_sum (i : Fin M.n) (b : M.B i) (c : M.C i) :
    left (∑ a : M.A i, ∑ d : M.A i, M.wt i b c a d • M.pair i b c a d) =
      (M.theta i).mass c •
        ∑ a : M.A i, M.leftWeight ⟨i,a,b⟩ • M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩ := by
  simp only [left_sum, left_smul, left_pair, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl ?_
  intro a _
  apply congrArg (· • M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩)
  simp only [leftWeight, wt, Amplitudes.mass]
  ring

theorem right_pair_sum (i : Fin M.n) (b : M.B i) (c : M.C i) :
    right (∑ a : M.A i, ∑ d : M.A i, M.wt i b c a d • M.pair i b c a d) =
      (M.beta i).mass b •
        ∑ a : M.A i, M.rightWeight ⟨i,a,c⟩ • M.R.unit ⟨i,a,c⟩ ⟨i,a,c⟩ := by
  simp only [right_sum, right_smul, right_pair, smul_ite, smul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl ?_
  intro a _
  apply congrArg (· • M.R.unit ⟨i,a,c⟩ ⟨i,a,c⟩)
  simp only [rightWeight, wt, Amplitudes.mass]
  ring

theorem left_rho : left M.rho = M.L.diagonal M.leftWeight := by
  rw [M.expansion, left_sum, Frame.diagonal, Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [left_sum, Fintype.sum_prod_type, Finset.sum_comm (f := fun a b =>
    M.leftWeight ⟨i,a,b⟩ • M.L.unit ⟨i,a,b⟩ ⟨i,a,b⟩)]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [left_sum]
  simp only [M.left_pair_sum, ← Finset.sum_smul, Amplitudes.total, one_smul]

theorem right_rho : right M.rho = M.R.diagonal M.rightWeight := by
  rw [M.expansion, right_sum, Frame.diagonal, Fintype.sum_sigma]
  refine Finset.sum_congr rfl ?_
  intro i _
  conv_lhs => arg 1; rw [Finset.sum_comm]
  rw [right_sum, Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro c _
  rw [right_sum]
  simp only [M.right_pair_sum, ← Finset.sum_smul, Amplitudes.total, one_smul]

theorem rho_trace : trace M.rho = 1 := by
  rw [← left_trace, M.left_rho, Frame.diagonal_trace, Fintype.sum_sigma]
  have e {I : Type} [Fintype I] (r : Amplitudes I) (z : ℂ) : (∑ i, z * r.mass i) = z := by
    rw [← Finset.mul_sum, r.total, mul_one]
  rw [← M.p.total]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl (fun a _ => e (M.beta i) (M.p.mass i * (M.eta i).mass a))).trans
    (e (M.eta i) (M.p.mass i))

def density : Density X Y := ⟨M.rho, M.rho_pos, M.rho_trace⟩

variable [DecidableEq X] [DecidableEq Y]

private theorem pair_balanced (i : Fin M.n) (b : M.B i) (c : M.C i) (a d : M.A i) :
    (left M.rho ⊗ₖ (1 : Op Y)) * M.pair i b c a d * ((1 : Op X) ⊗ₖ right M.rho) =
      ((1 : Op X) ⊗ₖ right M.rho) * M.pair i b c a d * (left M.rho ⊗ₖ (1 : Op Y)) := by
  simp only [left_rho, right_rho, pair, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one]
  simp only [Frame.diagonal_mul, Frame.mul_diagonal, Matrix.smul_kronecker,
    Matrix.kronecker_smul, smul_smul]
  have e : M.rightWeight ⟨i,d,c⟩ * M.leftWeight ⟨i,a,b⟩ =
      M.rightWeight ⟨i,a,c⟩ * M.leftWeight ⟨i,d,b⟩ := by
    simp only [leftWeight, rightWeight]
    ring
  rw [e]

/-- Matched states satisfy the polynomial test without a full-rank
hypothesis on either marginal. -/
theorem passes : Passes M.rho := by
  rw [passes_iff]
  have hl (P Q : Op (X × Y)) :
      P * M.rho * Q =
        ∑ i, ∑ b : M.B i, ∑ c : M.C i, ∑ a : M.A i, ∑ d : M.A i,
          M.wt i b c a d • (P * M.pair i b c a d * Q) := by
    rw [M.expansion]
    simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [hl, hl]
  simp only [M.pair_balanced]

end Blocks

theorem Matched.passes {R : Op (X × Y)} (h : Matched R) : Passes R := by
  classical
  obtain ⟨M, rfl⟩ := h
  exact M.passes

theorem matched_marginal_pass (t : Marginal.Tensor K X Y)
    (h : Matched (choi (ofTensor t))) : Marginal.Pass t :=
  (passes_choi_iff t).mp h.passes


end Holant.Channel
