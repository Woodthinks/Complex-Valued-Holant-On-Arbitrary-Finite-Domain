import Holant.RankOpen
import Holant.RankWord
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The extension matrix can be chosen over the same number field as
the ordinary returns. All rank choices concern actual products. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Holant.Interpolation Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

theorem retract_matrix {K : Type} [Field K] (A : Matrix D D K) :
    ∃ G : Matrix D D K, A * G * A = A := by
  let f := Matrix.toLin' A
  obtain ⟨r,hr⟩ := LinearMap.exists_rightInverse_of_surjective f.rangeRestrict
    f.range_rangeRestrict
  obtain ⟨g,hg⟩ := r.exists_extend
  refine ⟨LinearMap.toMatrix' g,?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
  apply LinearMap.ext
  intro v
  change f (g (f v)) = f v
  have e : g (f v) = r (f.rangeRestrict v) := LinearMap.congr_fun hg (f.rangeRestrict v)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun hr (f.rangeRestrict v))

variable {P A G N : Mat D} {p : D × D}
variable (K : Type) [Field K] [Algebra K ℂ]

theorem lift_over {R : Set (Mat D)} (ho : Over K R) (ha : A ∈ R) :
    ∃ G : Mat D, A * G * A = A ∧ ∀ p : D × D, Over K (lift A G p '' R) := by
  let f := algebraMap K ℂ
  obtain ⟨B,hB⟩ := ho A ha
  change f.mapMatrix B = A at hB
  obtain ⟨U,hU⟩ := retract_matrix B
  refine ⟨f.mapMatrix U,by rw [← hB,← map_mul,← map_mul,hU],?_⟩
  rintro p _ ⟨M,hm,rfl⟩
  obtain ⟨C,hC⟩ := ho M hm
  change f.mapMatrix C = M at hC
  have sc (V : Matrix D D K) : f.mapMatrix (C p.1 p.2 • V) =
      f (C p.1 p.2) • f.mapMatrix V := by
    ext i j
    exact map_mul f _ _
  refine ⟨B * (C - C p.1 p.2 • U) + C p.1 p.2 • 1,?_⟩
  rw [← RingHom.mapMatrix_apply,map_add,map_mul,map_sub,sc,sc,map_one]
  rw [lift,← hB,← hC]
  rfl

omit [DecidableEq D] in
theorem some_entry (hn : P ≠ 0) : ∃ p : D × D, P p.1 p.2 ≠ 0 := by
  by_contra! h
  exact hn (Matrix.ext fun i j => h (i,j))

variable [CharZero K] [FiniteDimensional ℚ K]

theorem least_step (R : Submonoid (Mat D)) (hs : Over K (R : Set (Mat D)))
    (hp : P * P = P) (he : P p.1 p.2 ≠ 0) (hc : tab P ∈ cone (tab '' (R : Set (Mat D))))
    (ha : A ∈ R) (hu : Through P A)
    (hmin : ∀ M ∈ R, Through P M → A.rank ≤ M.rank) :
    Step (R : Set (Mat D)) A (A * P * A) := by
  obtain ⟨G,hG,hg⟩ := lift_over K hs ha
  let J := good P A p (R : Set (Mat D))
  let H := lift A G p '' J
  have h₀ : Over K H := by
    rintro _ ⟨M,hm,rfl⟩
    exact hg p _ ⟨M,hm.1,rfl⟩
  have h₁ : ∀ M ∈ H, IsUnit M := by
    rintro _ ⟨M,hm,rfl⟩
    exact lift_unit hG hm.2.2
      (hmin _ (R.mul_mem (R.mul_mem ha hm.1) ha) hm.2.1)
  have h₂ : ∀ U ∈ H, ∃ V ∈ R, Agrees A U V := by
    rintro _ ⟨N,hN,rfl⟩
    exact ⟨A*N,R.mul_mem ha hN.1,N*A,(lift_action hG _ N).trans (Matrix.mul_assoc _ _ _),
      Matrix.mul_assoc _ _ _⟩
  have hm := lift_cone A G p (good_dense hp hu he hc)
  have z := word_after K h₀ h₁ h₂ hm 1
  rwa [Matrix.mul_one,lift_action hG] at z

end Holant.Rank
