import Holant.Cayley

/-! A sufficiently small unitary is a rotation of a diagonal matrix
with uniformly small eigenangles. No continuous choice of basis is made. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Gauge

open Filter Topology Matrix

theorem uniform_near {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {a : X} (S : Set (X × Y)) (h : ∀ y, S ∈ 𝓝 (a,y)) :
    ∀ᶠ x in 𝓝 a, ∀ y, (x,y) ∈ S := by
  have hc : IsClosed (Prod.fst '' (interior S)ᶜ) :=
    isClosedMap_fst_of_compactSpace _ isOpen_interior.isClosed_compl
  have ha : a ∉ Prod.fst '' (interior S)ᶜ := by
    rintro ⟨⟨x,y⟩,hxy,hx⟩
    change x = a at hx
    subst x
    exact hxy (mem_interior_iff_mem_nhds.mpr (h y))
  filter_upwards [hc.isOpen_compl.mem_nhds ha] with x hx
  intro y
  apply interior_subset (s := S)
  by_contra hne
  exact hx ⟨(x,y),hne,rfl⟩

variable {D : Type} [Fintype D] [DecidableEq D]

theorem invertible_near :
    ∀ᶠ U : Rot D in 𝓝 1, IsUnit (1 + U.val) := by
  have h : Continuous (fun U : Rot D => (1 + U.val).det) :=
    (continuous_const.add continuous_subtype_val).matrix_det
  have h₀ : (1 + (1 : Rot D).val).det ≠ 0 := by
    change (1 + 1 : M D).det ≠ 0
    rw [← two_smul ℂ (1 : M D),Matrix.det_smul, Matrix.det_one]
    simp
  filter_upwards [(h.tendsto 1).eventually_ne h₀] with U hu
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)

theorem based_one (W : Rot D) : based 1 W = 1 := by
  change star W.val * 1 * W.val = 1
  rw [mul_one]
  exact W.property.1

theorem arg_near {a : ℝ} (ha : 0 < a) (i : D) :
    ∀ᶠ U : Rot D in 𝓝 1, ∀ W : Rot D, |(based U W i i).arg| < a := by
  let : CompactSpace (Rot D) := compact_rot
  refine uniform_near (X := Rot D) (Y := Rot D)
    {p | |(based p.1 p.2 i i).arg| < a} ?_
  intro W
  let f (p : Rot D × Rot D) := based p.1 p.2 i i
  have hc : Continuous f := by
    have v : Continuous (fun p : Rot D × Rot D => p.2.val) := continuous_subtype_val.comp continuous_snd
    have u : Continuous (fun p : Rot D × Rot D => p.1.val) := continuous_subtype_val.comp continuous_fst
    exact ((v.star.mul u).mul v).matrix_elem i i
  have h : f (1,W) = 1 := by simp [f,based_one]
  have hx : ContinuousAt (fun p => |(f p).arg|) (1,W) :=
    ((Complex.continuousAt_arg (show f (1,W) ∈ Complex.slitPlane from h.symm ▸
      Complex.one_mem_slitPlane)).comp (hc.continuousAt)).abs
  exact hx.eventually (p := fun r => r < a) (gt_mem_nhds (by simp [h,ha]))

theorem phase_near {a : ℝ} (ha : 0 < a) :
    ∀ᶠ U : Rot D in 𝓝 1, ∃ (W : Rot D) (s : D → ℝ), (∀ i, |s i| < a) ∧
      W⁻¹ * U * W = phaseRot s := by
  have h : ∀ᶠ U : Rot D in 𝓝 1, ∀ i, ∀ W : Rot D, |(based U W i i).arg| < a :=
    eventually_all.mpr (arg_near ha)
  filter_upwards [h,invertible_near] with U he hi
  obtain ⟨W,hW⟩ := based_diag U hi
  refine ⟨W,fun i => (based U W i i).arg,fun i => he i W,Subtype.ext ?_⟩
  exact diag_phase (based_rot U W) hW

end Holant.Gauge
