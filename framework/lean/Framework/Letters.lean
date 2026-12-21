import Framework.PairRank
import Framework.Products
import Framework.Padding

/-! A basis in which a cap pairs each letter with its unique mate.
All expansions use the bilinear pairing, including on complex states. -/
set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section
namespace Holant.Framework
open Spaces Matrix

structure Letters (D I : Type) [Fintype D] [Fintype I] where
  U : Matrix D I ℂ
  τ : I → I
  inv : Function.Involutive τ
  size : Fintype.card D = Fintype.card I
  rule : ∀ i j, (Uᵀ*U) i j ≠ 0 ↔ j=τ i

namespace Letters
variable {D I A B : Type} [Fintype D] [Fintype I] (S : Letters D I)

def w (i : I) := (S.Uᵀ*S.U) (S.τ i) i
theorem nz (i : I) : S.w i ≠ 0 := (S.rule _ _).mpr (S.inv i).symm

def V : Matrix I D ℂ := Matrix.of fun i d => (S.w i)⁻¹*S.U d (S.τ i)

theorem vu [DecidableEq I] : S.V*S.U=1 := by
  ext i j
  simp only [Matrix.mul_apply,V,Matrix.of_apply,mul_assoc,← Finset.mul_sum]
  change (S.w i)⁻¹ * (S.Uᵀ*S.U) (S.τ i) j=_
  by_cases h : i=j
  · subst j; rw [one_apply_eq]; exact inv_mul_cancel₀ (S.nz _)
  have z : (S.Uᵀ*S.U) (S.τ i) j=0 := by
    by_contra b
    exact h (((S.rule _ _).mp b).trans (S.inv _)).symm
  rw [z,mul_zero,one_apply_ne h]

theorem uv [DecidableEq D] : S.U*S.V=1 := by
  classical
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ S.size).mpr S.vu

variable [Fintype A]

def word (x : A → I) : Table D A := fun z => ∏ a, S.U (z a) (x a)

def scale (x : A → I) := ∏ a, S.w (x a)
theorem scale_ne (x : A → I) : S.scale x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => S.nz _

variable [DecidableEq A]

def read (x : A → I) : Table D A →ₗ[ℂ] ℂ where
  toFun f := ∑ y, (∏ a, S.V (x a) (y a)) * f y
  map_add' _ _ := by simp [mul_add,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum,mul_left_comm]

theorem read_apply (x : A → I) (f : Table D A) :
    S.read x f = ∑ y, (∏ a, S.V (x a) (y a)) * f y := rfl

theorem delta [DecidableEq I] (x y : A → I) :
    S.read x (S.word y) = if x=y then 1 else 0 := by
  have k := congrFun (congrFun (CapBasis.tensor_mul A S.V S.U) x) y
  rw [S.vu,CapBasis.tensor_one,Matrix.one_apply] at k
  exact k.symm

theorem expand (f : Table D A) : ∑ x, S.read x f • S.word x = f := by
  classical
  have h := CapBasis.tensor_mul A S.U S.V
  rw [S.uv,CapBasis.tensor_one] at h
  funext y
  have k := congrArg (fun M => (M *ᵥ f) y) h.symm
  rw [Matrix.one_mulVec,← Matrix.mulVec_mulVec] at k
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,word,read_apply,CapBasis.tensor,
    Matrix.mulVec,dotProduct,Matrix.of_apply,mul_comm] using k

theorem pair_read (x : A → I) (f : Table D A) :
    (∑ y, f y * S.word (S.τ ∘ x) y) = S.scale x * S.read x f := by
  rw [read_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm,← mul_assoc,scale,← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by
    simp only [V,Matrix.of_apply,← mul_assoc,mul_inv_cancel₀ (S.nz _),one_mul,
      Function.comp_apply]

end Letters
end Holant.Framework
