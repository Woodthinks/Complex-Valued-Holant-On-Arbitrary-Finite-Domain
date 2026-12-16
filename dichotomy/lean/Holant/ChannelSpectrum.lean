import Holant.ChannelIsometry
import Mathlib.Tactic.Linarith

/-!
# Spectrum of the weighted channel

Multiplication on both sides by the quarter power of the marginal takes
the weighted inner product to the ordinary Hilbert--Schmidt one. This
gives a concrete positive semidefinite representative of the channel.
Schwarz and invariance of the faithful state give the upper spectral bound.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

variable [DecidableEq X] [DecidableEq Y]

/-- Vectorize a matrix after the quarter-power change of coordinates. -/
def coordinates {D : Op X} (h : D.PosDef) : Op X ≃ₗ[ℂ] (X × X → ℂ) where
  toFun A p := gamma (root D) A p.1 p.2
  invFun v := invGamma (root D) (Matrix.of fun i j => v (i,j))
  left_inv A := invGamma_gamma (root_pd h) A
  right_inv v := by
    funext p
    simp only [gamma_invGamma (root_pd h), Matrix.of_apply]
  map_add' A B := by
    funext p
    simp only [gamma, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' z A := by
    funext p
    simp only [gamma, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply,
      RingHom.id_apply]

theorem coordinates_inner {D : Op X} (h : D.PosDef) (A B : Op X) :
    star (coordinates h A) ⬝ᵥ coordinates h B = weighted D A B := by
  rw [weighted_gram]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

variable {V : K → Matrix X Y ℂ}

def linear (V : K → Matrix X Y ℂ) : Op X →ₗ[ℂ] Op X where
  toFun := S V
  map_add' A B := applyK_add _ A B
  map_smul' z A := applyK_smul _ z A

def model (h : Supported V) : Op (X × X) :=
  LinearMap.toMatrix' (((coordinates h.target).toLinearMap.comp (linear V)).comp
    (coordinates h.target).symm.toLinearMap)

theorem model_mulVec (h : Supported V) (A : Op X) :
    model h *ᵥ coordinates h.target A = coordinates h.target (S V A) := by
  rw [model, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem model_inner (h : Supported V) (u v : X × X → ℂ) :
    star u ⬝ᵥ (model h *ᵥ v) = star (model h *ᵥ u) ⬝ᵥ v := by
  obtain ⟨A, rfl⟩ := (coordinates h.target).surjective u
  obtain ⟨B, rfl⟩ := (coordinates h.target).surjective v
  rw [model_mulVec, model_mulVec, coordinates_inner, coordinates_inner, S_selfadjoint h]

theorem model_hermitian (h : Supported V) : (model h).IsHermitian := by
  ext i j
  have he := model_inner h (Pi.single i 1) (Pi.single j 1)
  simpa [Matrix.mulVec_single_one, single_dotProduct, dotProduct_single] using he.symm

theorem model_psd (h : Supported V) : (model h).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨model_hermitian h, ?_⟩
  intro u
  obtain ⟨A, rfl⟩ := (coordinates h.target).surjective u
  rw [model_mulVec, coordinates_inner]
  exact S_nonneg h A

theorem expectation_nonneg {D A : Op X} (hd : D.PosSemidef) (ha : A.PosSemidef) :
    0 ≤ trace (D * A) := by
  have h : (gamma D A).PosSemidef := by
    simpa only [gamma, root_star] using ha.mul_mul_conjTranspose_same (root D)
  rw [← gamma_one hd, ← gamma_slide, Matrix.one_mul]
  exact h.trace_nonneg

theorem expectation_pos {D : Op X} (hd : D.PosDef) {A : Op X} (ha : A ≠ 0) :
    0 < (trace (D * (A * Aᴴ))).re := by
  have hp := Matrix.posSemidef_self_mul_conjTranspose A
  have hn : trace (D * (A * Aᴴ)) ≠ 0 := by
    rw [Ne, trace_faithful hd hp]
    intro he
    apply ha
    rw [← Matrix.trace_mul_conjTranspose_self_eq_zero_iff]
    rw [he, Matrix.trace_zero]
  have h := Complex.nonneg_iff.mp (expectation_nonneg hd.posSemidef hp)
  exact lt_of_le_of_ne h.1 (fun he => hn (Complex.ext he.symm h.2.symm))

theorem eigen_le_one (h : Supported V) {A : Op X} (ha : A ≠ 0) (r : ℝ)
    (he : S V A = (r : ℂ) • A) : r ≤ 1 := by
  have hn := expectation_nonneg h.target.posSemidef (schwarz_pos (S_one h) A)
  change 0 ≤ trace (sigma V * (S V (A * Aᴴ) - S V A * (S V A)ᴴ)) at hn
  rw [Matrix.mul_sub, Matrix.trace_sub, S_preserves h, he] at hn
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hn
  have hre := (Complex.nonneg_iff.mp hn).1
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have hp := expectation_pos h.target ha
  by_contra! hbig
  have hsq : 1 < r * r := by nlinarith
  exact (not_le_of_gt (mul_lt_mul_of_pos_right hsq hp))
    (by simpa only [one_mul, mul_assoc] using sub_nonneg.mp hre)

def values (h : Supported V) : X × X → ℝ := (model_hermitian h).eigenvalues

theorem values_nonneg (h : Supported V) (i : X × X) : 0 ≤ values h i :=
  (model_psd h).eigenvalues_nonneg i

theorem values_eigen (h : Supported V) (i : X × X) :
    ∃ A : Op X, A ≠ 0 ∧ S V A = (values h i : ℂ) • A := by
  let e := (model_hermitian h).eigenvectorBasis
  obtain ⟨A, hd⟩ := (coordinates h.target).surjective (⇑(e i))
  refine ⟨A, ?_, ?_⟩
  · intro ha
    rw [ha, map_zero] at hd
    apply e.orthonormal.ne_zero i
    ext j
    exact congrFun hd.symm j
  · apply (coordinates h.target).injective
    rw [← model_mulVec, map_smul, hd]
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      (model_hermitian h).mulVec_eigenvectorBasis i

theorem values_le_one (h : Supported V) (i : X × X) : values h i ≤ 1 := by
  obtain ⟨A, ha, he⟩ := values_eigen h i
  exact eigen_le_one h ha _ he

end Holant.Channel
