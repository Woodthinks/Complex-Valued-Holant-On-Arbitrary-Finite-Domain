import Holant.RankInverse

/-! Word interpolation in a corner of the ambient algebra. The
idempotent is available. No change of basis is made by the oracle. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type} [Fintype D] [DecidableEq D]
variable {P U : Mat D} {p : D × D} {S : Set (Mat D)}

theorem refl_step (S : Set (Mat D)) (U : Mat D) : Step S U U := by
  refine ⟨[],by simp,?_⟩
  exact subset_cone _ ⟨⟨1,Set.mem_singleton _⟩,congrArg tab (one_mul _)⟩

theorem supported_dense (hp : P * P = P) (hl : P * U = U) (hr : U * P = U)
    (ht : Through P U) (he : U p.1 p.2 ≠ 0) (hc : tab U ∈ cone (tab '' S)) :
    tab U ∈ cone (tab '' good P P p S) := by
  have nz : probe P P p (mat (tab U)) ≠ 0 := by
    change (corner P (P * U * P)).det * U p.1 p.2 ≠ 0
    rw [hl,hr]
    exact mul_ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp ht).ne_zero he
  apply cone_mono _ (cone_restrict (regular_probe P P p) hc (probe_smul hp P p) nz)
  rintro _ ⟨⟨M,hM,rfl⟩,h⟩
  exact subset_cone _ ⟨M,good_iff.mpr ⟨hM,h⟩,rfl⟩

variable (K : Type) [Field K] [CharZero K] [Algebra K ℂ] [FiniteDimensional ℚ K]

theorem supported_step (R : Submonoid (Mat D)) (hs : Over K (R : Set (Mat D)))
    (hp : P*P = P) (hm : P ∈ R) (hl : P*U = U) (hr : U*P = U) (ht : Through P U)
    (hc : tab U ∈ cone (tab '' (R : Set (Mat D)))) :
    Step (R : Set (Mat D)) P U := by
  by_cases h : U = 0
  · have eq : P = 0 := by
      apply IsUnit.mul_left_cancel (show IsUnit (corner P U) from ht)
      rw [corner_right hp,hl,hr,h,mul_zero]
    rw [h,eq]
    exact refl_step _ _
  obtain ⟨p,he⟩ := some_entry h
  obtain ⟨G,hG,hg⟩ := lift_over K hs hm
  let J := good P P p (R : Set (Mat D))
  let H := lift P G p '' J
  have h₀ : Over K H := by
    rintro _ ⟨M,hm',rfl⟩
    exact hg p _ ⟨M,hm'.1,rfl⟩
  have h₁ : ∀ M ∈ H, IsUnit M := by
    rintro _ ⟨M,hm',rfl⟩
    exact lift_unit hG hm'.2.2 (through_rank hp hm'.2.1)
  have h₂ : ∀ Y ∈ H, ∃ V ∈ R, Agrees P Y V := by
    rintro _ ⟨N,hN,rfl⟩
    exact ⟨P*N,R.mul_mem hm hN.1,N*P,(lift_action hG _ N).trans (Matrix.mul_assoc _ _ _),
      Matrix.mul_assoc _ _ _⟩
  have hx := lift_cone P G p (supported_dense hp hl hr ht he hc)
  have z := word_after K h₀ h₁ h₂ hx 1
  rwa [Matrix.mul_one,lift_action hG,hl,hr] at z

end Holant.Rank
