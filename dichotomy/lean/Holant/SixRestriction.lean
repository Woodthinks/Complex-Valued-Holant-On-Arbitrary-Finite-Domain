import Holant.ChannelExpandTrace

/-! The three-bundle identity is unchanged by embedding its two
surviving wires into larger spaces. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

variable {L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L]
    [DecidableEq Z] [DecidableEq L] {A : Matrix X Z ℂ} {B : Matrix Y L ℂ}

omit [DecidableEq L] [Fintype Y] in
theorem right_expand (h : Aᴴ * A = 1) (B : Matrix Y L ℂ) (M : Op (Z × L)) :
    right (expand (A ⊗ₖ B) M) = expand B (right M) := by
  classical
  have he : (expand (A ⊗ₖ B) M).submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X) =
      expand (B ⊗ₖ A) (M.submatrix (Equiv.prodComm L Z) (Equiv.prodComm L Z)) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    simp only [expand,Matrix.submatrix_apply,Equiv.prodComm_apply,Matrix.mul_apply,
      Matrix.conjTranspose_apply]
    refine Fintype.sum_equiv (Equiv.prodComm Z L) _ _ fun ⟨a,b⟩ => ?_
    simp only [Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.kronecker_apply]
    rw [mul_comm (A l a)]
    congr 1
    refine Fintype.sum_equiv (Equiv.prodComm Z L) _ _ fun ⟨c,d⟩ => ?_
    simp only [Equiv.prodComm_apply,Prod.swap_prod_mk,Matrix.kronecker_apply]
    rw [mul_comm (A j c)]
  change left ((expand (A ⊗ₖ B) M).submatrix (Equiv.prodComm Y X) (Equiv.prodComm Y X)) = _
  rw [he,left_expand B h]
  rfl

omit [Fintype Z] [Fintype L] in
theorem iso_pair (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,ha,hb,
    Matrix.one_kronecker_one]

variable [DecidableEq X] [DecidableEq Y]
theorem passes_restrict {M : Op (Z × L)} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (ht : Passes (expand (A ⊗ₖ B) M)) : Passes M := by
  let W := A ⊗ₖ B
  have left1 (T : Op Z) : (expand A T ⊗ₖ (1 : Op Y)) * W = W * (T ⊗ₖ 1) := by
    unfold W
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      expand,Matrix.mul_assoc (A * T),ha, Matrix.mul_one]
  have right1 (T : Op L) : ((1 : Op X) ⊗ₖ expand B T) * W = W * (1 ⊗ₖ T) := by
    unfold W
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
      expand,Matrix.mul_assoc (B * T),hb, Matrix.mul_one]
  have left2 (T : Op Z) : Wᴴ * (expand A T ⊗ₖ (1 : Op Y)) = (T ⊗ₖ 1) * Wᴴ := by
    have he := congrArg Matrix.conjTranspose (left1 Tᴴ)
    simpa only [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,
      expand_star,conjTranspose_conjTranspose] using he
  have right2 (T : Op L) : Wᴴ * ((1 : Op X) ⊗ₖ expand B T) = (1 ⊗ₖ T) * Wᴴ := by
    have he := congrArg Matrix.conjTranspose (right1 Tᴴ)
    simpa only [conjTranspose_mul,conjTranspose_kronecker,conjTranspose_one,
      expand_star,conjTranspose_conjTranspose] using he
  rw [passes_iff,left_expand _ hb,right_expand ha] at ht
  have h {U V : Op (X × Y)} {T F : Op (Z × L)} (hu : U * W = W * T)
      (hv : Wᴴ * V = F * Wᴴ) : U * expand W M * V = expand W (T * M * F) := by
    rw [expand,expand,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.mul_assoc _ Wᴴ,hv]
    simp only [Matrix.mul_assoc]
  rw [h (left1 _) (right2 _),h (right1 _) (left2 _)] at ht
  have he := congrArg (expand Wᴴ) ht
  have hw : Wᴴ * W = 1 := iso_pair ha hb
  rw [expand_pull hw,expand_pull hw] at he
  exact (passes_iff M).mpr he

end Holant.Six
