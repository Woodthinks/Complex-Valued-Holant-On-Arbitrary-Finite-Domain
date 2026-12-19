import Holant.ClassicalTensor

/-!
# Opposite projective bases through a unitary pair
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel
variable {X Y I : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {W : Matrix X Y ℂ} (hu : W * Wᴴ = 1) (hv : Wᴴ * W = 1)
  [Fintype I] [AddCommGroup I] (T : Projective X I)

def turn (hu : W * Wᴴ = 1) (hv : Wᴴ * W = 1) : Op X ≃ₗ[ℂ] Op Y where
  toFun M := (Wᴴ * M * W)ᵀ
  invFun N := W * Nᵀ * Wᴴ
  left_inv M := by
    dsimp only
    rw [Matrix.transpose_transpose,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,
      Matrix.one_mul,Matrix.mul_assoc,hu,Matrix.mul_one]
  right_inv N := by
    dsimp only
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_assoc,hv,
      Matrix.mul_one,Matrix.transpose_transpose]
  map_add' A B := by rw [Matrix.mul_add,Matrix.add_mul,Matrix.transpose_add]
  map_smul' c M := by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.transpose_smul]; rfl

include hu hv in
theorem turn_unit (i : I) :
    ((Wᴴ * T.U i * W)ᵀ)ᴴ * (Wᴴ * T.U i * W)ᵀ = 1 := by
  rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc W Wᴴ,hu,Matrix.one_mul,
    ← Matrix.mul_assoc (T.U i),mul_eq_one_comm.mp (T.unit i),Matrix.one_mul,hv,Matrix.transpose_one]

def partner (hu : W * Wᴴ = 1) (hv : Wᴴ * W = 1) : Projective Y I where
  U i := (Wᴴ * T.U i * W)ᵀ
  unit := T.turn_unit hu hv
  closed i j := by
    obtain ⟨c,hc,ht⟩ := T.closed j i
    refine ⟨c,hc,?_⟩
    rw [← Matrix.transpose_mul,Matrix.mul_assoc,Matrix.mul_assoc,
      Matrix.mul_assoc Wᴴ (T.U i),← Matrix.mul_assoc W Wᴴ,hu,Matrix.one_mul,← Matrix.mul_assoc (T.U j),ht,add_comm,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.transpose_smul,Matrix.mul_assoc]
  off i hi := by
    rw [Matrix.trace_transpose,Matrix.trace_mul_comm,← Matrix.mul_assoc,hu,
      Matrix.one_mul,T.off i hi]
  basis := by
    obtain ⟨E,hE⟩ := T.basis
    exact ⟨E.map (turn hu hv), fun i => by rw [Module.Basis.map_apply,hE]; rfl⟩

end Holant.Pauli.Projective
