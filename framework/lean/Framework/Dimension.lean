import Framework.Isoclinic

/-! The dimension gap for real minimum-rank planes. -/
set_option autoImplicit false
set_option maxHeartbeats 790000
noncomputable section
namespace Holant.Framework.Euclidean
open Matrix Submodule
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S : Submonoid (Matrix D D ℝ)} {X Y : Matrix D R ℝ}

theorem same_plane (x : Xᵀ*X=1) (y : Yᵀ*Y=1) {a : ℝ}
    (e : (Xᵀ*Y)ᵀ*(Xᵀ*Y)=a • (1 : Matrix R R ℝ)) (lt : Fintype.card D < 2*Fintype.card R) :
    (1-X*Xᵀ)*Y=0 := by
  let Q := 1-X*Xᵀ
  have sym : Qᵀ=Q := by unfold Q; rw [transpose_sub,transpose_one,transpose_mul,transpose_transpose]
  have z : Q*X=0 := by
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,x,Matrix.mul_one,sub_self]
  have i : Q*Q=Q := by
    change Q*(1-X*Xᵀ)=Q
    rw [mul_sub,mul_one,← Matrix.mul_assoc,z,Matrix.zero_mul,sub_zero]
  have g : (Q*Y)ᵀ*(Q*Y)=(1-a) • (1 : Matrix R R ℝ) := by
    rw [transpose_mul,sym,← Matrix.mul_assoc,Matrix.mul_assoc Yᵀ Q,i,
      Matrix.mul_assoc Yᵀ Q]
    unfold Q
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,y,sub_smul,one_smul,← e,
      transpose_mul,transpose_transpose,Matrix.mul_assoc,Matrix.mul_assoc]
  by_cases h : 1-a=0
  · rw [h,zero_smul] at g
    exact by_contradiction fun n => gram_ne n g
  have b := rank_add_rank_le_card_of_mul_eq_zero z
  have r : X.rank=Fintype.card R := by rw [← rank_transpose_mul_self X,x,rank_one]
  have s := scalar_rank h g
  have t := rank_mul_le_left Q Y
  omega

def orbitSpan (S : Submonoid (Matrix D D ℝ)) (X : Matrix D R ℝ) :=
  span ℝ {x : D → ℝ | ∃ W ∈ S, ∃ v : R → ℝ, (W*X) *ᵥ v = x}

theorem Terminal.gap [Nonempty R] (f : Terminal S X) (h : Closed S)
    (reach : orbitSpan S X=⊤) (lt : Fintype.card R < Fintype.card D) :
    2*Fintype.card R ≤ Fintype.card D := by
  by_contra! high
  let Q := 1-X*Xᵀ
  have le : orbitSpan S X ≤ Q.mulVecLin.ker := by
    apply span_le.mpr
    rintro _ ⟨W,w,v,rfl⟩
    have z : Q*(W*X)=0 := by
      by_cases zero : W*X=0
      · rw [zero,Matrix.mul_zero]
      obtain ⟨_,a,p,b,y⟩ := f.translate h w zero
      obtain ⟨t,e⟩ := f.isoclinic h S.one_mem b
      rw [Matrix.one_mul] at e
      have eq : Q*(a • W*X)=0 := same_plane f.orth y e high
      rw [Matrix.smul_mul,Matrix.mul_smul] at eq
      exact (smul_eq_zero.mp eq).resolve_left p.ne'
    rw [SetLike.mem_coe,LinearMap.mem_ker,Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec,z,Matrix.zero_mulVec]
  have hz : Q.mulVecLin.ker=⊤ := top_unique (reach ▸ le)
  have he : Q=0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec]
    exact LinearMap.mem_ker.mp (hz.symm ▸ (show Pi.single i (1 : ℝ) ∈
      (⊤ : Submodule ℝ (D → ℝ)) from trivial))
  have r := frame_rank f.orth
  rw [← sub_eq_zero.mp he,Matrix.rank_one] at r
  omega

end Holant.Framework.Euclidean
