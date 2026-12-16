import Holant.WordMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Returns on a prescribed image

An operator on the image of P is invertible there exactly when adjoining
the identity on its complement gives a unit. The lift used for word
interpolation instead adjoins a homogeneous scalar on the complement of
the image of A. The lift is an auxiliary matrix, never an oracle query.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Rank
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

abbrev Mat (D : Type) := Matrix D D ℂ
def corner (P M : Mat D) := P * M * P + (1-P)
def Through (P A : Mat D) := IsUnit (corner P A)
def lift (A G : Mat D) (p : D × D) (N : Mat D) :=
  A * (N - N p.1 p.2 • G) + N p.1 p.2 • (1 : Mat D)

variable {P A G N : Mat D} {p : D × D}

theorem corner_mul (hp : P * P = P) (M N : Mat D) :
    corner P M * corner P N = corner P (M * P * N) := by
  have c : (1-P) * (1-P) = 1-P := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hp,sub_self,sub_zero]
  have e (M : Mat D) : P*M*P*(1-P) = 0 := by
    rw [mul_sub,mul_one,Matrix.mul_assoc (P*M) P P,hp,sub_self]
  have f (M : Mat D) : (1-P)*(P*M*P) = 0 := by
    rw [sub_mul,one_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,sub_self]
  unfold corner
  rw [add_mul,mul_add,mul_add,e,f,c,add_zero,zero_add,
    Matrix.mul_assoc (P*M) P (P*N*P),← Matrix.mul_assoc P,← Matrix.mul_assoc P,hp]
  simp only [Matrix.mul_assoc]

theorem corner_one (hp : P * P = P) : corner P 1 = 1 := by
  rw [corner,mul_one,hp,add_sub_cancel]

theorem corner_smul (hp : P * P = P) (M : Mat D) (t : ℂ) :
    corner P (t • M) = corner P (t • (1 : Mat D)) * corner P M := by
  rw [corner_mul hp,Matrix.smul_mul,one_mul,Matrix.smul_mul,corner,corner,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,
    ← Matrix.mul_assoc P P M,hp]

theorem through_rank (hp : P * P = P) (h : Through P A) : P.rank ≤ A.rank := by
  have e : corner P A * P = P * A * P := by
    rw [corner,add_mul,Matrix.mul_assoc (P*A),hp,sub_mul,one_mul,hp,sub_self,add_zero]
  have z := Matrix.rank_mul_eq_right_of_isUnit_det (corner P A) P
    ((Matrix.isUnit_iff_isUnit_det _).mp h)
  rw [e] at z
  exact z.ge.trans ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _))

theorem through_square (hp : P * P = P) (h : Through P A) : Through P (A * P * A) := by
  unfold Through at *
  rw [← corner_mul hp]
  exact h.mul h

omit [DecidableEq D] in
theorem range_equal {A N : Mat D} (h : A.rank ≤ (A * N).rank) :
    LinearMap.range (A * N).mulVecLin = LinearMap.range A.mulVecLin := by
  apply Submodule.eq_of_le_of_finrank_le _ h
  rw [mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem lift_action (h : A * G * A = A) (p : D × D) (N : Mat D) :
    lift A G p N * A = A * N * A := by
  rw [lift,mul_sub,Matrix.mul_smul,add_mul,sub_mul,Matrix.smul_mul,
    Matrix.smul_mul,one_mul,h,sub_add_cancel]

theorem lift_unit (h : A * G * A = A) (hp : N p.1 p.2 ≠ 0)
    (hr : A.rank ≤ (A*N*A).rank) : IsUnit (lift A G p N) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  let t := N p.1 p.2
  let H := N - t • G
  have he : LinearMap.range (A*N*A).mulVecLin = LinearMap.range A.mulVecLin := by
    rw [Matrix.mul_assoc] at hr ⊢
    exact range_equal hr
  intro v
  have hmem : A *ᵥ H *ᵥ v ∈ LinearMap.range (A*N*A).mulVecLin := by
    rw [he]
    exact ⟨H *ᵥ v,rfl⟩
  obtain ⟨x,hx⟩ := hmem
  have hz : lift A G p N *ᵥ A *ᵥ x = (A * H) *ᵥ v := by
    rw [mulVec_mulVec,lift_action h,← mulVec_mulVec v]
    exact hx
  refine ⟨t⁻¹ • (v - A *ᵥ x),?_⟩
  rw [mulVec_smul,mulVec_sub,hz]
  change t⁻¹ • ((A * H + t • (1 : Mat D)) *ᵥ v - (A * H) *ᵥ v) = v
  rw [add_mulVec,smul_mulVec,one_mulVec,add_sub_cancel_left,inv_smul_smul₀ hp]

end Holant.Rank
