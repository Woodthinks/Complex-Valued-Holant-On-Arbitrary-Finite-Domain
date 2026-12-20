import Holant.ClassicalInside

/-! Restriction to isometric supports retains each individual KMS block,
with the same block index on the two presentations. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Inside
open Matrix Channel MatchedSpace
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X Y Z K : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K]
  [DecidableEq Z] [DecidableEq K]
  {U : Matrix X Z ℂ} {V : Matrix Y K ℂ} {R : Op (Z × K)}

theorem restricted_blocks (M : Blocks X Y) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (he : M.rho = expand (U ⊗ₖ V) R) :
    ∃ (N : Blocks Z K) (e : Fin N.n ≃ Fin M.n), N.rho = R ∧
      ∀ i,expand U (block N i) = block M (e i) := by
  have ha := left_restriction M hu hv he
  have hb := right_restriction M hu hv he
  let N := M.relocate Uᴴ Vᵀ ha hb
  have hi : (U ⊗ₖ V)ᴴ * (U ⊗ₖ V) = 1 := by
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hu,hv,Matrix.one_kronecker_one]
  have hn : N.rho = R := by
    have h : expand (U ⊗ₖ V)ᴴ M.rho = R := by rw [he,expand_pull hi]
    have ht : ((Vᵀ)ᴴ)ᵀ = Vᴴ := by ext; rfl
    rw [Matrix.conjTranspose_kronecker,← ht,Blocks.rho,expand_choi] at h
    unfold N
    rw [Blocks.rho,M.kraus_relocate,h]
  refine ⟨N,Equiv.refl _,hn,?_⟩
  intro i
  unfold N
  rw [block_relocated,recover_blocks M ha]
  rfl

end Holant.Pauli.Inside
