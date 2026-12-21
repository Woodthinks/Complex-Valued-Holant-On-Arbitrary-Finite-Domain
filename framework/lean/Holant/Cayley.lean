import Holant.OrbitLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Local eigenangles for arbitrary finite-dimensional unitary matrices.
The Cayley transform is Hermitian when -1 is off the spectrum. Its
eigenbasis diagonalizes the original matrix as well. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open Matrix Unitary Filter Topology

variable {D : Type} [Fintype D] [DecidableEq D]

def cayley (U : Rot D) : M D := Complex.I • ((1 - U.val) * (1 + U.val)⁻¹)

theorem cayley_mul (U : Rot D) (h : IsUnit (1 + U.val)) :
    cayley U * (1 + U.val) = Complex.I • (1 - U.val) := by
  rw [cayley, Matrix.smul_mul, mul_assoc, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp h), mul_one]

theorem cayley_hermitian (U : Rot D) (h : IsUnit (1 + U.val)) : (cayley U).IsHermitian := by
  let B := 1 + U.val
  have e : star B * (cayley U * B) = Complex.I • (star U.val - U.val) := by
    have hU : star U.val * U.val = 1 := U.property.1
    unfold B
    rw [cayley_mul U h, Matrix.mul_smul, star_add, star_one, add_mul, one_mul,
      mul_sub, mul_one, hU]
    abel_nf
  have he := congrArg star e
  have hi : star Complex.I = -Complex.I := Complex.conj_I
  rw [star_mul,star_mul,star_star,star_smul,hi,neg_smul,star_sub,star_star,
    ← smul_neg,neg_sub,← e,mul_assoc] at he
  change star (cayley U) = cayley U
  exact h.mul_right_cancel (h.star.mul_left_cancel he)

def based (U W : Rot D) : M D := star W.val * U.val * W.val

theorem based_rot (U W : Rot D) : based U W ∈ Matrix.unitaryGroup D ℂ :=
  mul_mem (mul_mem (star_mem W.property) U.property) W.property

theorem based_diag (U : Rot D) (hu : IsUnit (1 + U.val)) :
    ∃ W : Rot D, ∀ i j, i ≠ j → based U W i j = 0 := by
  let h := cayley_hermitian U hu
  let W := h.eigenvectorUnitary
  have e : star W.val * cayley U * W.val = diag h.eigenvalues := by
    have e' := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_apply, coe_star, star_star] at e'
    exact e'
  have t : diag h.eigenvalues * (1 + based U W) = Complex.I • (1 - based U W) := by
    have h₁ : star W.val * W.val = 1 := W.property.1
    have h₂ : W.val * star W.val = 1 := W.property.2
    have a : W.val * (1 + based U W) = (1 + U.val) * W.val := by
      rw [based, mul_add,mul_one, ← mul_assoc, ← mul_assoc,h₂,one_mul,add_mul,one_mul]
    rw [← e, mul_assoc,a,mul_assoc,← mul_assoc (cayley U),cayley_mul _ hu,Matrix.smul_mul,
      Matrix.mul_smul,sub_mul,one_mul,mul_sub,h₁,based,mul_assoc]
  refine ⟨W,fun i j hij => ?_⟩
  have hij' := congrArg (fun A : M D => A i j) t
  simp only [diag,Matrix.diagonal_mul,Matrix.add_apply,Matrix.one_apply,hij,ite_false,
    Matrix.smul_apply,Matrix.sub_apply,zero_add,zero_sub,smul_eq_mul,mul_neg] at hij'
  have hn : (h.eigenvalues i : ℂ) + Complex.I ≠ 0 := by
    intro he
    have v := congrArg Complex.im he
    simp at v
  exact (mul_eq_zero.mp (show ((h.eigenvalues i : ℂ) + Complex.I) * based U W i j = 0 by
    rw [add_mul,hij',neg_add_cancel])).resolve_left hn

def cis (s : ℝ) : ℂ := Complex.exp (s * Complex.I)

theorem cis_unit (s : ℝ) : cis s * star (cis s) = 1 := by
  rw [cis,Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add,
    map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg,add_neg_cancel,Complex.exp_zero]

theorem cis_neg (s : ℝ) : cis (-s) = star (cis s) := by
  simp [cis,← Complex.exp_conj]

def phaseRot (s : D → ℝ) : Rot D :=
  ⟨diagonal (fun i => cis (s i)),Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal]
    ext i j
    simp only [diagonal_apply,Pi.star_apply,cis_unit,Matrix.one_apply])⟩

theorem diag_phase {A : M D} (ha : A ∈ Matrix.unitaryGroup D ℂ)
    (h : ∀ i j, i ≠ j → A i j = 0) :
    A = (phaseRot (fun i => (A i i).arg)).val := by
  ext i j
  change A i j = diagonal (fun k => cis (A k k).arg) i j
  rw [Matrix.diagonal_apply]
  split
  · next e =>
    subst j
    have hu := orthogonal_row (⟨A,ha⟩ : Rot D) i i
    change ∑ k, A i k * star (A i k) = _ at hu
    rw [Fintype.sum_eq_single i (by intro k hk; rw [h i k hk.symm,zero_mul]),ite_eq_left rfl] at hu
    have hn : ‖A i i‖ = 1 := by
      have eq := congrArg norm hu
      rw [norm_mul,norm_star,norm_one] at eq
      nlinarith [norm_nonneg (A i i)]
    simpa only [cis,hn,Complex.ofReal_one,one_mul] using (Complex.norm_mul_exp_arg_mul_I (A i i)).symm
  · next e => exact h _ _ e

end Holant.Gauge
