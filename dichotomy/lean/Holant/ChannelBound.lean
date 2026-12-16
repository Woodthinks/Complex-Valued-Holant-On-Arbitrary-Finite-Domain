import Holant.Channel
import Mathlib.Tactic.LinearCombination

/-!
# A sharp gap for the ordinary marginal test

The proof works with one column of the joint marginal. For a PSD matrix R,
the projector onto that column is bounded by the diagonal weight times R.
The ordinary identity puts each slice of the column in an eigenspace of Q.
Summing the resulting squared norms gives the lower bound with no dependence
on the dimensions. The matrices need not have full support or trace one.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


/-- Gram elimination at a nonzero diagonal entry, valid also for singular R. -/
theorem gram_column {R : Op X} (h : R.PosSemidef) (i : X) (hi : R i i ≠ 0) :
    (R i i • R - vecMulVec (fun j => R j i) (fun j => R i j)).PosSemidef := by
  classical
  let E : Op X := Matrix.single i i 1
  let M : Op X := 1 - (R i i)⁻¹ • (R * E)
  have hsingle (j k : X) : (R * E * R) j k = R j i * R i k := by
    rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [show E = Matrix.single i i (1 : ℂ) from rfl, Matrix.mul_single_apply_same, mul_one]
    · intro z _ hzi
      rw [show E = Matrix.single i i (1 : ℂ) from rfl, Matrix.mul_single_apply_of_ne _ _ _ _ _ hzi,
        zero_mul]
  have hkill : M * R * E = 0 := by
    simp only [M, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
    rw [sub_eq_zero]
    ext j k
    by_cases hk : k = i
    · subst k
      change (R * Matrix.single i i (1 : ℂ)) j i = (R i i)⁻¹ * (R * E * R * Matrix.single i i (1 : ℂ)) j i
      rw [Matrix.mul_single_apply_same, Matrix.mul_single_apply_same, hsingle, mul_one, mul_one,
        mul_comm (R j i), inv_mul_cancel_left₀ hi]
    · simp only [Matrix.smul_apply, E, Matrix.mul_single_apply_of_ne _ _ _ _ _ hk, smul_zero]
  have he : Eᴴ = E := by simp [E]
  have heq : M * R * Mᴴ = M * R := by
    conv => lhs; arg 2; unfold M
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, he, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, hkill, Matrix.zero_mul, smul_zero, sub_zero]
  have hp := (h.mul_mul_conjTranspose_same M).smul (show 0 ≤ R i i from h.diag_nonneg)
  rw [heq] at hp
  unfold M at hp
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, smul_sub, smul_inv_smul₀ hi] at hp
  rw [show vecMulVec (fun j => R j i) (fun j => R i j) = R * E * R from
    (Matrix.ext hsingle).symm]
  exact hp

omit [Fintype Y] in
theorem block_le_right {R : Op (X × Y)} (h : R.PosSemidef) (x : X) :
    R.submatrix (Prod.mk x) (Prod.mk x) ≤ right R := by
  have he : right R = ∑ a : X, R.submatrix (Prod.mk a) (Prod.mk a) := by
    ext i j
    simp only [right, Matrix.of_apply, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [he]
  exact Finset.single_le_sum (f := fun a : X => R.submatrix (Prod.mk a) (Prod.mk a))
    (fun a _ => (h.submatrix _).nonneg) (Finset.mem_univ x)

def slice (R : Op (X × Y)) (i : X × Y) (x : X) (y : Y) : ℂ := R (x,y) i

theorem slice_le {R : Op (X × Y)} (h : R.PosSemidef) (i : X × Y) (hi : R i i ≠ 0) (x : X) :
    vecMulVec (slice R i x) (star (slice R i x)) ≤ R i i • right R := by
  have hp := (gram_column h i hi).submatrix (Prod.mk x)
  have he : (R i i • R - vecMulVec (fun j => R j i) (fun j => R i j)).submatrix
      (Prod.mk x) (Prod.mk x) = R i i • R.submatrix (Prod.mk x) (Prod.mk x) -
        vecMulVec (slice R i x) (star (slice R i x)) := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply,
      Pi.star_apply, slice, h.isHermitian.apply]
  rw [he] at hp
  refine (sub_nonneg.mp hp.nonneg).trans ?_
  exact smul_le_smul_of_nonneg_left (block_le_right h x) h.diag_nonneg

omit [Fintype X] in
theorem eigenvector_norm_le {Q : Op Y} {v : Y → ℂ} {a b c : ℂ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : vecMulVec v (star v) ≤ c • Q) (he : a • (Q *ᵥ v) = b • v) :
    a * (star v ⬝ᵥ v) ≤ b * c := by
  by_cases hv : v = 0
  · simpa [hv] using mul_nonneg hb hc
  have he' : a * (star v ⬝ᵥ Q *ᵥ v) = b * (star v ⬝ᵥ v) := by
    simpa only [dotProduct_smul, smul_eq_mul] using congrArg (fun w => star v ⬝ᵥ w) he
  have hp := (sub_nonneg.mpr h).posSemidef.dotProduct_mulVec_nonneg v
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_smul, smul_eq_mul] at hp
  change 0 ≤ c * (star v ⬝ᵥ Q *ᵥ v) - (star v ⬝ᵥ v) * (star v ⬝ᵥ v) at hp
  apply le_of_mul_le_mul_right _ (Matrix.dotProduct_star_self_pos_iff.mpr hv)
  calc
    _ = a * ((star v ⬝ᵥ v) * (star v ⬝ᵥ v)) := by rw [mul_assoc]
    _ ≤ a * (c * (star v ⬝ᵥ Q *ᵥ v)) := mul_le_mul_of_nonneg_left (sub_nonneg.mp hp) ha
    _ = b * c * (star v ⬝ᵥ v) := by rw [mul_left_comm, he']; ring

variable [DecidableEq X] [DecidableEq Y]

/-- In eigenbases of the marginals the identity selects exact ratios,
including when some of the eigenvalues are zero. -/
theorem slice_eigenvector {R : Op (X × Y)} (h : Passes R) {p : X → ℂ} {q : Y → ℂ}
    (hl : left R = diagonal p) (hr : right R = diagonal q) (x i : X) (j : Y) :
    p i • (right R *ᵥ slice R (i,j) x) = (p x * q j) • slice R (i,j) x := by
  funext y
  have hd := h x y i j
  simp [hl, hr, Matrix.diagonal_apply, mul_ite, ite_mul] at hd
  rw [hr, Pi.smul_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, smul_eq_mul, slice]
  linear_combination -hd

omit [DecidableEq X] [DecidableEq Y] in
theorem square_slice {R : Op (X × Y)} (h : R.PosSemidef) (i : X × Y) :
    (R * R) i i = ∑ x, star (slice R i x) ⬝ᵥ slice R i x := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, dotProduct, Pi.star_apply, slice,
    h.isHermitian.apply]

theorem pass_bound_at {R : Op (X × Y)} (h : Passes R) (hR : R.PosSemidef)
    {p : X → ℂ} {q : Y → ℂ} (hl : left R = diagonal p) (hr : right R = diagonal q)
    (i : X) (j : Y) (hne : R (i,j) (i,j) ≠ 0) :
    p i * (R * R) (i,j) (i,j) ≤ trace R * q j * R (i,j) (i,j) := by
  have hp : ∀ x, 0 ≤ p x := Matrix.posSemidef_diagonal_iff.mp (hl ▸ left_pos hR)
  have hq : ∀ y, 0 ≤ q y := Matrix.posSemidef_diagonal_iff.mp (hr ▸ right_pos hR)
  rw [square_slice hR, ← left_trace, hl, Matrix.trace_diagonal, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ =>
    eigenvector_norm_le (hp i) (mul_nonneg (hp x) (hq j)) hR.diag_nonneg
      (slice_le hR _ hne x) (slice_eigenvector h hl hr x i j)

/-- An unnormalized form of the marginal gap. If the nonzero spectrum of R
is at least d and the first marginal is at least e, every nonzero eigenvalue
of the second marginal is at least d*e / trace R. -/
theorem pass_bound {R : Op (X × Y)} (h : Passes R) (hR : R.PosSemidef)
    {p : X → ℂ} {q : Y → ℂ} (hl : left R = diagonal p) (hr : right R = diagonal q)
    {d e : ℂ} (hd : 0 ≤ d) (hgap : d • R ≤ R * R) (he : ∀ x, e ≤ p x) (j : Y)
    (hne : q j ≠ 0) : d * e ≤ trace R * q j := by
  obtain ⟨i, hi⟩ : ∃ i, R (i,j) (i,j) ≠ 0 := by
    by_contra! hc
    apply hne
    rw [← Matrix.diagonal_apply_eq q j, ← hr]
    simp [right, hc]
  have hp : ∀ x, 0 ≤ p x := Matrix.posSemidef_diagonal_iff.mp (hl ▸ left_pos hR)
  have hdg : d * R (i,j) (i,j) ≤ (R * R) (i,j) (i,j) :=
    sub_nonneg.mp ((sub_nonneg.mpr hgap).posSemidef.diag_nonneg)
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hR.diag_nonneg hi.symm)
  calc
    _ ≤ d * p i * R (i,j) (i,j) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (he i) hd) hR.diag_nonneg
    _ = p i * (d * R (i,j) (i,j)) := by ring
    _ ≤ p i * (R * R) (i,j) (i,j) := mul_le_mul_of_nonneg_left hdg (hp i)
    _ ≤ trace R * q j * R (i,j) (i,j) := pass_bound_at h hR hl hr i j hi

end Holant.Channel