import Framework.Countable
import Framework.Saturated

/-! Projective finiteness in a saturated corner without a field-degree
hypothesis. We take the image of a compact sphere under conjugation,
which forgets scalar multiples, and use the compact torsion lemma. -/
set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section
namespace Holant.Framework.Rows
open Matrix Holant.Interpolation Projective
open scoped Kronecker
variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : Submonoid (Matrix D D ℂ)}

theorem action_at {A : Matrix D D ℂ} (u : IsUnit A) : ContinuousAt action A := by
  have inv := continuousAt_matrix_inv A (by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero)
  let f := fun p : Matrix D D ℂ × Matrix D D ℂ => p.1 ⊗ₖ p.2ᵀ
  have cf : Continuous f := by
    refine continuous_matrix fun ⟨i,j⟩ ⟨k,l⟩ => ?_
    exact (continuous_fst.matrix_elem i k).mul (continuous_snd.matrix_elem l j)
  exact cf.continuousAt.comp (continuousAt_id.prodMk inv)

variable [Nonempty D]

theorem Saturated.compact (sat : Saturated S)
    (full : ∀ M ∈ S, M ≠ 0 → IsUnit M) :
    IsCompact (((units S).map action) : Set (Matrix (D × D) (D × D) ℂ)) := by
  let L : Set (D × D → ℂ) := {v | mat v ∈ S} ∩ Metric.sphere 0 1
  have cp : IsCompact L := (isCompact_sphere _ _).inter_left sat.closed
  let f := fun v : D × D → ℂ => action (mat v)
  have hu (v) (hv : v ∈ L) : mat v ∈ units S := by
    refine ⟨hv.1,full _ hv.1 ?_⟩
    intro e
    have v0 : v = 0 := by rw [← tab_mat v,e]; rfl
    have ne := mem_sphere_zero_iff_norm.mp hv.2
    rw [v0,norm_zero] at ne
    exact zero_ne_one ne
  have cont : Continuous (mat : (D × D → ℂ) → Matrix D D ℂ) :=
    continuous_matrix fun i j => continuous_apply (i,j)
  have cf : ContinuousOn f L := fun v hv =>
    ((action_at (hu v hv).2).comp cont.continuousAt).continuousWithinAt
  rw [Submonoid.coe_map]
  have e : f '' L = action '' (units S : Set (Matrix D D ℂ)) := by
    ext M
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨_,hu _ hv,rfl⟩
    · rintro ⟨A,hA,rfl⟩
      have nz : tab A ≠ 0 := fun h => hA.2.ne_zero (tab_inj (B := 0) h)
      let a : ℂ := (↑‖tab A‖ : ℂ)⁻¹
      have na : a ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr nz))
      refine ⟨tab (a • A),⟨?_,?_⟩,?_⟩
      · change mat (tab (a • A)) ∈ S
        rw [mat_tab]
        exact sat.smul hA.1 _
      · rw [mem_sphere_zero_iff_norm]
        change ‖a • tab A‖ = 1
        rw [norm_smul,show ‖a‖ = ‖tab A‖⁻¹ by
          unfold a
          rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)
      · unfold f
        rw [mat_tab,action_scale A na]
  rw [← e]
  exact cp.image_of_continuousOn cf

theorem Saturated.finite (sat : Saturated S) (full : ∀ M ∈ S, M ≠ 0 → IsUnit M) :
    (directions S).Finite := by
  let _ : CompactSpace ((units S).map action) := isCompact_iff_compactSpace.mp (sat.compact full)
  rw [directions,finite_classes_iff_action _ (fun _ h => h.2),← Submonoid.coe_map]
  apply (sat.compact full).finite
  apply isDiscrete_iff_discreteTopology.mpr
  apply Torsion.isolated
  rintro _ ⟨A,ha,rfl⟩
  exact (finiteOrder_iff A).mp (sat.periodic full ha)

end Holant.Framework.Rows
