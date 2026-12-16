import Holant.ChannelLimit

/-!
# The state-preserving conditional expectation

The limiting spectral projection is transported back to ordinary operator
coordinates. It fixes the identity, preserves adjoints and the faithful
state, and commutes with left and right multiplication by fixed operators.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

open Filter Topology

variable [DecidableEq X] [DecidableEq Y] {V : K → Matrix X Y ℂ}

/-- The spectral projection written on the original operator space. -/
def expectation (h : Supported V) : Op X →ₗ[ℂ] Op X :=
  (coordinates h.target).symm.toLinearMap.comp
    ((limitModel h).mulVecLin.comp (coordinates h.target).toLinearMap)

theorem expectation_coordinates (h : Supported V) (A : Op X) :
    coordinates h.target (expectation h A) = limitModel h *ᵥ coordinates h.target A := by
  exact LinearEquiv.apply_symm_apply _ _

theorem powers_coordinates (h : Supported V) (A : Op X) (m : ℕ) :
    model h ^ m *ᵥ coordinates h.target A = coordinates h.target ((S V)^[m] A) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, model_mulVec, Function.iterate_succ_apply']

theorem expectation_fixed (h : Supported V) (A : Op X) :
    S V (expectation h A) = expectation h A := by
  apply (coordinates h.target).injective
  rw [← model_mulVec h, expectation_coordinates, Matrix.mulVec_mulVec, model_limitModel]

theorem coordinates_symm_continuous {D : Op X} (h : D.PosDef) :
    Continuous (coordinates h).symm := by
  change Continuous (fun u : X × X → ℂ => invGamma (root D) (Matrix.of fun i j => u (i,j)))
  unfold invGamma
  apply Continuous.matrix_mul _ continuous_const
  apply Continuous.matrix_mul continuous_const
  exact continuous_matrix fun i j => continuous_apply (i,j)

theorem powers_tendsto (h : Supported V) (A : Op X) :
    Tendsto (fun m : ℕ => (S V)^[m] A) atTop (𝓝 (expectation h A)) := by
  let f : Op (X × X) → Op X := fun B =>
    (coordinates h.target).symm (B *ᵥ coordinates h.target A)
  have hc : Continuous f :=
    (coordinates_symm_continuous h.target).comp (continuous_id.matrix_mulVec continuous_const)
  have he : f (limitModel h) = expectation h A := rfl
  have hg (m : ℕ) : f (model h ^ m) = (S V)^[m] A := by
    unfold f
    rw [powers_coordinates, LinearEquiv.symm_apply_apply]
  simpa only [Function.comp_def, he, hg] using
    ((hc.tendsto (limitModel h)).comp (model_tendsto h))

theorem expectation_of_fixed (h : Supported V) {A : Op X} (ha : S V A = A) :
    expectation h A = A := by
  apply tendsto_nhds_unique (powers_tendsto h A)
  simp only [Function.iterate_fixed ha]
  exact tendsto_const_nhds

theorem expectation_idempotent (h : Supported V) (A : Op X) :
    expectation h (expectation h A) = expectation h A :=
  expectation_of_fixed h (expectation_fixed h A)

theorem expectation_range (h : Supported V) :
    LinearMap.range (expectation h) = (fixed h).toSubalgebra.toSubmodule := by
  ext A
  constructor
  · rintro ⟨B, rfl⟩
    exact expectation_fixed h B
  · intro ha
    exact ⟨A, expectation_of_fixed h ha⟩

theorem expectation_one (h : Supported V) : expectation h 1 = 1 :=
  expectation_of_fixed h (S_one h)

theorem expectation_star (h : Supported V) (A : Op X) :
    expectation h Aᴴ = (expectation h A)ᴴ := by
  have he (m : ℕ) : (S V)^[m] Aᴴ = ((S V)^[m] A)ᴴ := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact applyK_star _ _
  apply tendsto_nhds_unique (powers_tendsto h _)
  simp only [he]
  exact (continuous_id.matrix_conjTranspose.tendsto _).comp (powers_tendsto h A)

theorem expectation_positive (h : Supported V) {A : Op X} (ha : A.PosSemidef) :
    (expectation h A).PosSemidef := by
  have he (m : ℕ) : ((S V)^[m] A).PosSemidef := by
    induction m with
    | zero => exact ha
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact applyK_pos _ ih
  exact Matrix.posSemidef_is_closed.mem_of_tendsto (powers_tendsto h A) (Eventually.of_forall he)

theorem expectation_preserves (h : Supported V) (A : Op X) :
    trace (sigma V * expectation h A) = trace (sigma V * A) := by
  have he (m : ℕ) : trace (sigma V * (S V)^[m] A) = trace (sigma V * A) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', S_preserves h, ih]
  have hc : Continuous (fun B : Op X => trace (sigma V * B)) :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  apply tendsto_nhds_unique ((hc.tendsto _).comp (powers_tendsto h A))
  simp only [Function.comp_def, he]
  exact tendsto_const_nhds

theorem expectation_mul_left (h : Supported V) {A : Op X} (ha : S V A = A) (B : Op X) :
    expectation h (A * B) = A * expectation h B := by
  have he (m : ℕ) : (S V)^[m] (A * B) = A * (S V)^[m] B := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, S_mul_left h ha]
  have hc : Continuous (fun D : Op X => A * D) := continuous_const.matrix_mul continuous_id
  apply tendsto_nhds_unique (powers_tendsto h (A * B))
  simp only [he]
  exact (hc.tendsto _).comp (powers_tendsto h B)

theorem expectation_mul_right (h : Supported V) {A : Op X} (ha : S V A = A) (B : Op X) :
    expectation h (B * A) = expectation h B * A := by
  have he := congrArg Matrix.conjTranspose (expectation_mul_left h (fixed_star ha) Bᴴ)
  simpa only [← expectation_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using he

end Holant.Channel
