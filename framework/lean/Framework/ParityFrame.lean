import Framework.LocalFrame

/-! Normalization of the recovered frame. Even coordinates and every product of two odd coordinates survive the square-root choice. -/
set_option autoImplicit false
set_option maxHeartbeats 725000
noncomputable section
namespace Holant.Framework.Frames
open Matrix Interpolation

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

def degree (i : Coord F) := F.arity i.1

omit [DecidableEq D] in
theorem scalar (r : ℂ) (U : Matrix D D ℂ) (i : Coord F) :
    point F (r • U) i=r^degree i * point F U i := by
  simp only [degree,point,act,Matrix.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

namespace Chart
variable {c : Chart F} {y : Point F} {t : ℂ}

def normalized (c : Chart F) (y : Point F) (t : ℂ) := t⁻¹ • c.V y

theorem orthogonal (k : y ∈ hull (orbit F)) (w : t^2=c.z y) (p : t ≠ 0) :
    c.normalized y t*(c.normalized y t)ᵀ=1 := by
  rw [normalized,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,c.gram k,
    smul_smul,smul_smul,← w,← pow_two,← mul_pow,inv_mul_cancel₀ p,one_pow,one_smul]

theorem even (k : y ∈ hull (orbit F)) (w : t^2=c.z y) (p : t ≠ 0)
    (i : Coord F) (e : Even (degree i)) : point F (c.normalized y t) i=y i := by
  obtain ⟨n,h⟩ := e
  rw [← two_mul] at h
  have u : point F (c.V y) i=c.z y^n*y i := by
    refine holds (c.regular_entry i) ((c.regz.pow n).mul (Regular.var _)) ?_ k
    intro U f
    obtain ⟨z,r,l⟩ := c.rule _ f
    rw [r,l,scalar,h,pow_mul]
  rw [normalized,scalar,u,← w,← pow_mul,← h,← mul_assoc,← mul_pow,inv_mul_cancel₀ p,one_pow,one_mul]

theorem pair (k : y ∈ hull (orbit F)) (w : t^2=c.z y) (p : t ≠ 0)
    (i j : Coord F) (e : Even (degree i+degree j)) :
    point F (c.normalized y t) i * point F (c.normalized y t) j=y i*y j := by
  obtain ⟨n,h⟩ := e
  rw [← two_mul] at h
  have u : point F (c.V y) i*point F (c.V y) j=c.z y^n*(y i*y j) := by
    refine holds ((c.regular_entry i).mul (c.regular_entry j))
      ((c.regz.pow n).mul ((Regular.var _).mul (Regular.var _))) ?_ k
    intro U f
    obtain ⟨z,r,l⟩ := c.rule _ f
    rw [r,l,scalar,scalar,mul_mul_mul_comm,← pow_add,h,pow_mul]
  rw [normalized,scalar,scalar,mul_mul_mul_comm,← pow_add,u,
    ← w,← pow_mul,← h,← mul_assoc,← mul_pow,inv_mul_cancel₀ p,one_pow,one_mul]

end Chart

end Holant.Framework.Frames
