import Holant.ClassicalSimultaneous

/-!
# Weighted slice spaces under isometric embeddings

Lifting the on-site density to the physical registers preserves
surjectivity on the tested side. Pullback on the observed side
recovers the intrinsic image exactly.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

variable {X Y Z L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L]

def liftOp (U : Matrix X Z ℂ) : Op Z →ₗ[ℂ] Op X where
  toFun := expand U
  map_add' _ _ := by simp only [expand,Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := expand_scalar _ _ _

omit [Fintype X] in
theorem lift_apply (U : Matrix X Z ℂ) (A : Op Z) : liftOp U A = expand U A := rfl

omit [Fintype X] in
theorem lift_slice (U : Matrix X Z ℂ) (V : Matrix Y L ℂ) {R : Op (Z × L)}
    (h : R.PosSemidef) (D : Op Y) :
    contraction (expand (U ⊗ₖ V) R) D = expand U (contraction R (expand Vᵀ D)) := by
  obtain ⟨W,rfl⟩ := exists_choi h
  have hg := expand_choi U (Vᴴ)ᵀ W
  have ht : ((Vᴴ)ᵀ)ᴴ = Vᵀ := by ext; simp
  rw [ht,Matrix.transpose_transpose] at hg
  rw [hg,contraction_choi,contraction_choi,embed_applyK,ht]
  simp only [expand,← ht,Matrix.conjTranspose_conjTranspose]

omit [Fintype X] in
theorem lift_slices (U : Matrix X Z ℂ) {V : Matrix Y L ℂ} [DecidableEq L]
    (hV : Vᴴ * V = 1) {R : Op (Z × L)} (hR : R.PosSemidef) :
    slices (expand (U ⊗ₖ V) R) = (slices R).map (liftOp U) := by
  apply le_antisymm
  · rintro _ ⟨D,rfl⟩
    exact ⟨_,slices_mem R (expand Vᵀ D),(lift_slice U V hR D).symm⟩
  rintro _ ⟨_,⟨D,rfl⟩,rfl⟩
  refine ⟨expand (Vᴴ)ᵀ D,?_⟩
  change contraction _ _ = expand U (contraction R D)
  rw [lift_slice U V hR,expand_comp,← Matrix.transpose_mul,hV,Matrix.transpose_one,
    show expand (1 : Op L) D = D by rw [expand,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]]

theorem pull_slices {U : Matrix X Z ℂ} {V : Matrix Y L ℂ} [DecidableEq L] [DecidableEq Z]
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) {R : Op (Z × L)} (hR : R.PosSemidef) :
    (slices (expand (U ⊗ₖ V) R)).map (liftOp Uᴴ) = slices R := by
  rw [lift_slices U hV hR,← Submodule.map_comp]
  have he : (liftOp Uᴴ).comp (liftOp U) = LinearMap.id := by
    apply LinearMap.ext
    exact expand_pull hU
  rw [he,Submodule.map_id]

end Center

end Holant.Pauli

