import Framework.RealDescent

/-! A geometric consequence of minimal rank. Every nonzero translated
frame admits a scalar normalization, and the cross Gram matrix of any
two such frames has a single singular value. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Euclidean
open Matrix
variable {D R : Type} [Fintype D] [DecidableEq D] [Fintype R] [DecidableEq R]
variable {S : Submonoid (Matrix D D ℝ)} {X Y : Matrix D R ℝ}
variable {W V : Matrix D D ℝ} {C : Matrix R R ℝ}

theorem positive_scalar (p : C.PosSemidef) {a : ℝ} (h : 0<a)
    (e : Cᵀ*C=a • (1 : Matrix R R ℝ)) : C=Real.sqrt a • (1 : Matrix R R ℝ) := by
  have ct : Cᵀ=C := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact p.isHermitian.eq
  rw [ct] at e
  have z := ((Matrix.PosDef.one.smul (Real.sqrt_pos.mpr h)).add_posSemidef p).isUnit
  apply z.mul_right_inj.mp
  rw [add_mul,add_mul,e,Matrix.smul_mul,one_mul,Matrix.smul_mul,one_mul,smul_smul,
    Real.mul_self_sqrt h.le,Matrix.mul_smul,mul_one,add_comm]

omit [DecidableEq D] [DecidableEq R] in
theorem gram_ne (x : X ≠ 0) : Xᵀ*X ≠ 0 := by
  intro z
  exact x ((Rank.zero_iff X).mp (by rw [← rank_transpose_mul_self X,z,rank_zero]))

omit [DecidableEq D] in
theorem scalar_rank {a : ℝ} (p : a ≠ 0) (e : Xᵀ*X=a • (1 : Matrix R R ℝ)) :
    X.rank=Fintype.card R := by
  rw [← rank_transpose_mul_self X,e]
  apply rank_of_det_ne_zero
  rw [det_smul,det_one,mul_one]
  exact pow_ne_zero _ p

omit [DecidableEq D] [Fintype R] in
theorem normalize {a : ℝ} (p : 0 < a) (e : Xᵀ*X=a • (1 : Matrix R R ℝ)) :
    ∃ c : ℝ, 0<c ∧ (c • X)ᵀ*(c • X)=1 := by
  refine ⟨(Real.sqrt a)⁻¹,inv_pos.mpr (Real.sqrt_pos.mpr p),?_⟩
  rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,e,smul_smul,← mul_inv,
    Real.mul_self_sqrt p.le,inv_smul_smul₀ p.ne']

namespace Terminal
variable [Nonempty R]

theorem translate (f : Terminal S X) (h : Closed S) (w : W ∈ S) (n : W*X ≠ 0) :
    (W*X).rank=Fintype.card R ∧ ∃ c : ℝ, 0<c ∧ c • W ∈ S ∧
      (c • W*X)ᵀ*(c • W*X)=1 := by
  have g : (W*X)ᵀ * (W*X) ∈ f.corner := by
    rw [transpose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Xᵀ Wᵀ W]
    exact f.read (S.mul_mem (h.tr _ w) w)
  have p : ((W*X)ᵀ * (W*X)).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  obtain ⟨a,b,e⟩ := f.conformal h g (gram_ne n)
  have r := positive_scalar p b e
  have u := Real.sqrt_pos.mpr b
  obtain ⟨c,z,t⟩ := normalize u r
  exact ⟨scalar_rank u.ne' r,c,z,h.scale _ w _,by rw [Matrix.smul_mul];exact t⟩

theorem isoclinic (f : Terminal S X) (h : Closed S) (w : W ∈ S) (v : V ∈ S) :
    let B := (W*X)ᵀ * (V*X)
    ∃ a : ℝ, Bᵀ*B=a • (1 : Matrix R R ℝ) := by
  dsimp only
  rw [transpose_mul W X,← Matrix.mul_assoc (Xᵀ*Wᵀ) V X,Matrix.mul_assoc Xᵀ Wᵀ V]
  exact ⟨_,f.trace_formula h (S.mul_mem (h.tr _ w) v)⟩

theorem orthogonal_inverse (f : Terminal S X) (h : Closed S) (c : C ∈ f.corner) (n : C ≠ 0) :
    C⁻¹ ∈ f.corner ∧ ∃ b : ℝ, 0 < b ∧ b • C ∈ f.corner ∧ Ortho (b • C) := by
  obtain ⟨a,p,e⟩ := f.conformal h c n
  have l := f.closed h
  have a1 : (a⁻¹ • Cᵀ)*C=1 := by rw [Matrix.smul_mul,e,inv_smul_smul₀ p.ne']
  obtain ⟨b,z,t⟩ := normalize p e
  exact ⟨by rw [Matrix.inv_eq_left_inv a1];exact l.scale _ (l.tr _ c) _,
    b,z,l.scale _ c _,t,mul_eq_one_comm.mp t⟩

end Terminal
end Holant.Framework.Euclidean
