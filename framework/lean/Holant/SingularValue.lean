import Holant.Rotation

/-! Singular value decomposition for an invertible edge action and compactness
of its unitary factors. The direct matrix determines the contragredient. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Gauge
open Matrix Unitary
open scoped ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D]

def diag (s : D → ℝ) : M D := diagonal (fun i => (s i : ℂ))

omit [Fintype D] in
theorem star_diag (s : D → ℝ) : star (diag s) = diag s := by
  ext i j
  by_cases e : i = j <;>
    simp [diag, e, Ne.symm]

theorem svd_matrix (A : M D) (ha : IsUnit A) :
    ∃ (U V : Rot D) (s : D → ℝ), (∀ i, 0 < s i) ∧ A = U.val * diag s * V.val := by
  have hp : (star A * A).PosDef := by
    simpa using (Matrix.IsUnit.posDef_star_left_conjugate_iff (x := 1) ha).2 PosDef.one
  let W := hp.1.eigenvectorUnitary
  let eigs := hp.1.eigenvalues
  have hpos (i : D) : 0 < eigs i := hp.eigenvalues_pos i
  have hd : star W.val * (star A * A) * W.val = diag eigs := by
    have h := hp.1.conjStarAlgAut_star_eigenvectorUnitary
    rw [conjStarAlgAut_apply, coe_star, star_star] at h
    exact h
  let s : D → ℝ := fun i => Real.sqrt (eigs i)
  let b : D → ℝ := fun i => (s i)⁻¹
  have hs (i : D) : 0 < s i := Real.sqrt_pos.2 (hpos i)
  have bs : diag b * diag s = 1 := by
    simp only [diag, diagonal_mul_diagonal]
    have e : (fun i => (b i : ℂ) * (s i : ℂ)) = fun _ : D => (1 : ℂ) := by
      funext i
      simp [b, (hs i).ne']
    rw [e, diagonal_one]
  have ss : diag s * diag s = diag eigs := by
    simp only [diag, diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    rw [← Complex.ofReal_mul, ← sq]
    exact congrArg Complex.ofReal (Real.sq_sqrt (hpos i).le)
  let U := A * W.val * diag b
  have hu : U ∈ Matrix.unitaryGroup D ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    unfold U
    rw [star_mul, star_mul, star_diag]
    have e : star W.val * star A * (A * W.val) = diag eigs := by
      simpa only [mul_assoc] using hd
    calc
      _ = diag b * (star W.val * star A * (A * W.val)) * diag b := by simp only [mul_assoc]
      _ = 1 := by rw [e, ← ss, ← mul_assoc, bs, one_mul, mul_eq_one_comm]; exact bs
  refine ⟨⟨U,hu⟩, star W, s, hs, ?_⟩
  change A = A * W.val * diag b * diag s * star W.val
  rw [mul_assoc _ (diag b), bs, mul_one, mul_assoc, W.property.2, mul_one]

theorem svd (g : Gauge D) :
    ∃ (u v : Rot D) (s : D → ℝ) (h : ∀ i, 0 < s i),
      g = (unit u).compose ((stretch s h).compose (unit v)) := by
  obtain ⟨u,v,s,h,he⟩ := svd_matrix g.directM g.direct_unit
  refine ⟨u,v,s,h,direct_inj ?_⟩
  rw [he, direct_compose, direct_compose, direct_stretch, direct_unitary, direct_unitary, mul_assoc]
  rfl

theorem entry_norm_le (U : Rot D) (i j : D) : ‖U i j‖ ≤ 1 := by
  have h := orthogonal_row U i i
  have he : ∑ k, Complex.normSq (U i k) = 1 := by
    have hr := congrArg Complex.re h
    simpa [Complex.star_def, Complex.mul_conj, Complex.re_sum] using hr
  have hk := Finset.single_le_sum (f := fun k => Complex.normSq (U i k))
    (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
  rw [he, Complex.normSq_eq_norm_sq] at hk
  nlinarith [norm_nonneg (U i j)]

theorem compact_rot : CompactSpace (Rot D) := by
  let B := {A : Matrix D D ℂ | ∀ i j, A i j ∈ Metric.closedBall (0 : ℂ) 1}
  have hb : IsCompact B := (isCompact_closedBall (0 : ℂ) 1).matrix
  have hc : IsClosed (unitaryGroup D ℂ : Set (Matrix D D ℂ)) := by
    have he : (unitaryGroup D ℂ : Set (Matrix D D ℂ)) = {A | star A * A = 1} := by
      ext
      exact Matrix.mem_unitaryGroup_iff'
    rw [he]
    exact isClosed_eq (continuous_id.star.mul continuous_id) continuous_const
  apply isCompact_iff_compactSpace.mp (hb.of_isClosed_subset hc _)
  intro A h i j
  rw [Metric.mem_closedBall, dist_zero_right]
  exact entry_norm_le ⟨A,h⟩ i j

end Holant.Gauge
