import Holant.ResidueRegisteredLineTurn
import Holant.ClassicalLiftBridge

/-! The normalized action of a full-rank paired slot sends a
transposed packet to the partner packet with inverted group labels. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Projective
open Matrix Channel Slot.Toral
open scoped Classical ComplexOrder

variable {X Y I : Type} [Fintype X] [DecidableEq X] [Nonempty X]
    [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype I] [AddCommGroup I]
    (T : Projective X I) {M : Matrix Y X ℂ}

omit [Nonempty Y] in
theorem unitary_line_transfer (left : Mᴴ * M = 1) (right : M * Mᴴ = 1) :
    ∃ R : Projective Y I, ∀ i,
      expand (paired M M) (T.lineProjector i)ᵀ = R.lineProjector (-i) := by
  have a : Mᵀ * (Mᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul,left,Matrix.transpose_one]
  have b : (Mᵀ)ᴴ * Mᵀ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,
      ← Matrix.transpose_mul,right,Matrix.transpose_one]
  let R := T.partner (W := Mᵀ) a b
  have card : Fintype.card X = Fintype.card Y :=
    Nat.pow_left_injective (n := 2) (by decide) (T.cardinality.symm.trans R.cardinality)
  refine ⟨R,fun i => ?_⟩
  have eq : R.U (-i) = M * (T.U (-i))ᵀ * Mᴴ := by
    change ((Mᵀ)ᴴ * T.U (-i) * Mᵀ)ᵀ = _
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [T.reflected_line i,expand_scalar,outer_expansion,Projective.lineProjector,eq,card]

theorem normalized_line_transfer (h : Proportional M) :
    ∃ R : Projective Y I, ∀ i,
      expand (adjointAction M) (T.lineProjector i)ᵀ = R.lineProjector (-i) := by
  obtain ⟨c,hc,a,b⟩ := h.normalize_both
  have one : normFactor (c • M) = 1 :=
    factor_value (by rw [b,one_smul])
  rw [← action_scale hc M,adjointAction,one,inv_one,one_smul]
  exact T.unitary_line_transfer a b

end Holant.Pauli.Projective
