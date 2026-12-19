import Holant.ClassicalImage

/-!
# Rectangular charts for a matched block

A chart sends the shared and spectator coordinates to the physical
orthonormal frame. The right Gram is the identity, the left Gram the
sector projection, and individual weighted units have explicit lifts.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace ClassicalSum.Slice

variable {X Y : Type} [Fintype X] [Fintype Y]
  (M : Blocks X Y) (j : Fin M.n)

def chart : Matrix X (M.A j × M.B j) ℂ :=
  Matrix.of fun x p => M.L.vec ⟨j,p⟩ x

theorem chart_iso : (chart M j)ᴴ * chart M j = 1 := by
  ext p q
  change star (M.L.vec ⟨j,p⟩) ⬝ᵥ M.L.vec ⟨j,q⟩ = _
  rw [M.L.orth,Matrix.one_apply]
  simp

theorem chart_proj : chart M j * (chart M j)ᴴ = block M j := by
  have he : block M j = ∑ p : M.A j × M.B j, M.L.unit ⟨j,p⟩ ⟨j,p⟩ := by
    rw [block,Frame.diagonal,Fintype.sum_sigma,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    intro k _ hk
    simp [hk]
  rw [he]
  ext x y
  rw [Matrix.mul_apply,Matrix.sum_apply]
  rfl

theorem chart_unit (p q : M.A j × M.B j) :
    expand (chart M j) (Matrix.single p q 1) = M.L.unit ⟨j,p⟩ ⟨j,q⟩ := by
  ext x y
  simp [expand,Matrix.mul_apply,Matrix.single_apply,chart,Frame.unit_apply,ite_and]

def beta : Op (M.B j) := Matrix.diagonal (M.beta j).mass

theorem chart_spectator (a d : M.A j) :
    expand (chart M j) (Matrix.single a d 1 ⊗ₖ beta M j) = spectator M j a d := by
  have hx : Matrix.single a d 1 ⊗ₖ beta M j =
      ∑ b : M.B j, (M.beta j).mass b • Matrix.single (a,b) (d,b) 1 := by
    ext ⟨u,b⟩ ⟨v,c⟩
    simp [beta,Matrix.diagonal_apply,Matrix.sum_apply,Matrix.single_apply,ite_and]
    split_ifs <;> rfl
  rw [hx,expand_sum]
  simp only [expand_scalar,chart_unit,spectator]

theorem change_iso {Z : Type} [Fintype Z] [DecidableEq Z] {U : Matrix X Z ℂ}
    (hU : Uᴴ * U = 1) (h : U * Uᴴ = block M j) :
    (Uᴴ * chart M j)ᴴ * (Uᴴ * chart M j) = 1 ∧
      Uᴴ * chart M j * (Uᴴ * chart M j)ᴴ = 1 := by
  constructor
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc U,h,← chart_proj,Matrix.mul_assoc,chart_iso,Matrix.mul_one,chart_iso]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc (chart M j),chart_proj,← h,Matrix.mul_assoc U,hU,Matrix.mul_one,hU]

end Center

end Holant.Pauli

