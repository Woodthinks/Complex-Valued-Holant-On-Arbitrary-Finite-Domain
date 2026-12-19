import Holant.ClassicalEigen

/-!
# Generalized Pauli coordinates on a recovered matrix space

In the basis of translates of a normalized eigenvector, each line acts as
translation followed by a character multiplier on the source coordinate.
The change of basis is unitary. All labels, phases and coordinates are
obtained from the two positive tests on the original splitting.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Channel Matrix Quadratic
open scoped MatrixOrder ComplexOrder

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] [AddCommGroup G]

namespace Projective

structure Weyl (T : Projective X G) (M : Planes T.chars) where
  L : T.Eigen M.L
  R : T.Eigen M.T
  normalized : star L.v ⬝ᵥ L.v = 1

variable (T : Projective X G)

theorem realization (M : Planes T.chars) : Nonempty (T.Weyl M) := by
  obtain ⟨A⟩ := T.exists_eigen M.left
  obtain ⟨B⟩ := T.exists_eigen M.right
  obtain ⟨C,hC⟩ := A.normalizable
  exact ⟨⟨C,B,hC⟩⟩

namespace Weyl

variable {T : Projective X G} {M : Planes T.chars} (W : T.Weyl M)

def vec (x : M.T) := W.R.lift x *ᵥ W.L.v

def line (a : M.T) (b : M.L) := W.R.lift a * W.L.lift b

theorem exchange (b : M.L) (x : M.T) :
    W.L.lift b * W.R.lift x = M.chars.val b x • (W.R.lift x * W.L.lift b) := by
  unfold Eigen.lift
  rw [Matrix.smul_mul,Matrix.mul_smul,T.swap,Matrix.smul_mul,Matrix.mul_smul]
  change _ = T.commutator b x • _
  simp only [smul_smul]
  congr 1
  ac_rfl

theorem diagonal (b : M.L) (x : M.T) :
    W.L.lift b *ᵥ W.vec x = M.chars.val b x • W.vec x := by
  rw [vec,Matrix.mulVec_mulVec,W.exchange,Matrix.smul_mulVec,← Matrix.mulVec_mulVec,W.L.fixed]

theorem translation (a x : M.T) : W.R.lift a *ᵥ W.vec x = W.vec (x+a) := by
  rw [vec,vec,Matrix.mulVec_mulVec,W.R.product,add_comm]

theorem action (a : M.T) (b : M.L) (x : M.T) :
    W.line a b *ᵥ W.vec x = M.chars.val b x • W.vec (x+a) := by
  rw [line,← Matrix.mulVec_mulVec,W.diagonal,Matrix.mulVec_smul,W.translation]

theorem unitary (a : M.T) (b : M.L) : (W.line a b)ᴴ * W.line a b = 1 := by
  rw [line,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (W.R.lift a)ᴴ,
    W.R.unitary,Matrix.one_mul,W.L.unitary]

theorem representative (a : M.T) (b : M.L) :
    ∃ c : ℂ, c ≠ 0 ∧ W.line a b = c • T.U (a.val + b.val) := by
  obtain ⟨d,hd,he⟩ := T.closed a b
  refine ⟨star (W.R.c a) * (star (W.L.c b) * d),?_,?_⟩
  · exact mul_ne_zero (star_ne_zero.mpr (W.R.nonzero a))
      (mul_ne_zero (star_ne_zero.mpr (W.L.nonzero b)) hd)
  · rw [line,Eigen.lift,Eigen.lift,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,
      mul_assoc]

theorem exhaustive (g : G) :
    ∃ (a : M.T) (b : M.L) (c : ℂ), c ≠ 0 ∧ T.U g = c • W.line a b := by
  obtain ⟨y,hy,x,hx,rfl⟩ := M.span g
  obtain ⟨c,hc,he⟩ := W.representative ⟨x,hx⟩ ⟨y,hy⟩
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,c⁻¹,inv_ne_zero hc,by rw [he,inv_smul_smul₀ hc,add_comm]⟩

theorem norm (x : M.T) : star (W.vec x) ⬝ᵥ W.vec x = 1 :=
  (preserve (W.R.unitary x) _ _).trans W.normalized

theorem orthogonal {x y : M.T} (h : x ≠ y) : star (W.vec x) ⬝ᵥ W.vec y = 0 := by
  obtain ⟨b,hb⟩ := M.chars.separates (x-y) (sub_ne_zero.mpr h)
  have hm : M.chars.val b x ≠ M.chars.val b y := by
    intro he
    exact hb (by rw [M.chars.sub,he,div_self (M.chars.nz _ _)])
  have hn : W.vec x ≠ 0 := by
    intro he
    have hh := W.norm x
    simp [he] at hh
  have he := preserve (W.L.unitary b) (W.vec x) (W.vec y)
  have hc := modulus (W.L.unitary b) hn (W.diagonal b x)
  rw [W.diagonal,W.diagonal,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    smul_eq_mul,← mul_assoc] at he
  by_contra hz
  have ht : star (M.chars.val b x) * M.chars.val b y = 1 :=
    mul_right_cancel₀ hz (he.trans (one_mul _).symm)
  exact hm (mul_left_cancel₀ (star_ne_zero.mpr (M.chars.nz _ _)) (hc.trans ht.symm))

/-- The orbit spans because the original lines span the full matrix algebra. -/
theorem determine {A : Op X} (h : ∀ x, A *ᵥ W.vec x = W.vec x) : A = 1 := by
  have hU (g : G) : A *ᵥ (T.U g *ᵥ W.L.v) = T.U g *ᵥ W.L.v := by
    obtain ⟨a,b,c,_,he⟩ := W.exhaustive g
    rw [he,Matrix.smul_mulVec,Matrix.mulVec_smul,line,← Matrix.mulVec_mulVec,W.L.fixed]
    exact congrArg (fun v => c • v) (h a)
  have hB (B : Op X) : A *ᵥ (B *ᵥ W.L.v) = B *ᵥ W.L.v := by
    obtain ⟨E,hE⟩ := T.basis
    rw [← E.sum_repr B,Matrix.sum_mulVec,Matrix.mulVec_sum]
    exact Finset.sum_congr rfl (fun g _ => by
      rw [hE,Matrix.smul_mulVec,Matrix.mulVec_smul,hU])
  apply Matrix.mulVec_injective
  funext v
  have he := hB (Matrix.vecMulVec v (star W.L.v))
  rw [Matrix.vecMulVec_mulVec,W.normalized,MulOpposite.op_one,one_smul] at he
  rwa [Matrix.one_mulVec]

def mat : Matrix X M.T ℂ := Matrix.of (fun i x => W.vec x i)

variable [Fintype M.T] [DecidableEq M.T]

theorem column (x : M.T) : W.mat *ᵥ Pi.single x 1 = W.vec x :=
  Matrix.mulVec_single_one _ _

omit [Fintype M.T] in
theorem columns : W.matᴴ * W.mat = 1 := by
  ext x y
  rw [Matrix.one_apply]
  change star (W.vec x) ⬝ᵥ W.vec y = _
  split
  next h => rw [h,W.norm]
  next h => exact W.orthogonal h

omit [DecidableEq M.T] in
theorem rows : W.mat * W.matᴴ = 1 := by
  classical
  apply W.determine
  intro x
  rw [← W.column,Matrix.mulVec_mulVec,Matrix.mul_assoc,W.columns,Matrix.mul_one]

omit [DecidableEq M.T] in
/-- The physical index change is a unitary coordinate change. -/
theorem coordinates (v : X → ℂ) : W.mat *ᵥ (W.matᴴ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec,W.rows,Matrix.one_mulVec]

theorem inv_coordinates (v : M.T → ℂ) : W.matᴴ *ᵥ (W.mat *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec,W.columns,Matrix.one_mulVec]

/-- The character times translation is in the exact form used in the Fourier solver. -/
theorem entries (a : M.T) (b : M.L) (z x : M.T) :
    (W.matᴴ * W.line a b * W.mat) z x = if z = x+a then M.chars.val b x else 0 := by
  have he : (W.matᴴ * W.line a b * W.mat) *ᵥ Pi.single x 1 =
      M.chars.val b x • Pi.single (x+a) 1 := by
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,W.column,W.action,
      Matrix.mulVec_smul,← W.column,W.inv_coordinates]
  rw [Matrix.mulVec_single_one] at he
  have hf := congrFun he z
  simpa only [Matrix.col_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero] using hf

end Weyl
end Projective

end Holant.Pauli

