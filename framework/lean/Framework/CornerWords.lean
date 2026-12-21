import Framework.PartialInverse
import Framework.Saturated

/-! In a paired rank factorization the small inverse lifts through the same two rectangular factors. The proof identifies the inverse with the interpolated one. -/
set_option autoImplicit false
set_option maxHeartbeats 1080000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Rows

variable {D L : Type} [Fintype D] [DecidableEq D] [Fintype L] [DecidableEq L]
variable {X Y : Matrix D L ℂ} {G H : Matrix L L ℂ}

def block (X : Matrix D L ℂ) (G : Matrix L L ℂ) (Y : Matrix D L ℂ) := X*G*Yᵀ

omit [DecidableEq D] in
theorem product {A B : Matrix D L ℂ} (k : Yᵀ*X=1) (G H : Matrix L L ℂ) :
    block A G Y * block X H B=block A (G*H) B := by
  unfold block
  rw [Matrix.mul_assoc (A * G),← Matrix.mul_assoc Yᵀ,← Matrix.mul_assoc Yᵀ,
    k,Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc A G]

omit [DecidableEq D] [DecidableEq L] in
theorem cross {A B : Matrix D L ℂ} (C : Matrix D D ℂ) :
    (A*Xᵀ)*C*(Y*Bᵀ)=block A (Xᵀ*C*Y) B := by
  unfold block
  simp only [Matrix.mul_assoc]

theorem lift_inverse (k : Yᵀ*X=1) (u : IsUnit G) :
    ∃ n, Chain.Stable (block X G Y) (block X G⁻¹ Y) n := by
  obtain ⟨n,W,m⟩ := Chain.exists_stable (block X G Y)
  have w : W=block X G⁻¹ Y := by
    apply m.corner (P := block X 1 Y)
    · rw [product k,Matrix.mul_one]
    · rw [product k,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp u)]
    rw [product k,Matrix.one_mul]
  exact ⟨n,w ▸ m⟩

theorem fourth (k : Yᵀ*X=1) (u : IsUnit G) (v : IsUnit H)
    {S : Submonoid (Matrix D D ℂ)} (sat : Saturated S)
    (a : block X G X ∈ S) (b : block Y H Y ∈ S) : block Y G⁻¹ Y ∈ S := by
  have t : Xᵀ*Y=1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose k
  have r := S.mul_mem a b
  rw [product t] at r
  obtain ⟨n,l⟩ := lift_inverse k (u.mul v)
  have z := l.available 1 0
  rw [pow_zero,mul_one] at z
  have f := S.mul_mem b (sat.chains r z)
  rwa [product k,Matrix.mul_inv_rev,← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp v),Matrix.one_mul] at f

end Holant.Framework.Incidence
