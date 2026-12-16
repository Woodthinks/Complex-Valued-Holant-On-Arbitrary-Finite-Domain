import Holant.ChannelExpansion

/-!
# The normalized return in the original wire spaces

The matrix below is built from the joint Gram array, its adjoint, and
the two marginal normalizers. The compression is used only in the proof
of the formula. Every positive integer power is covered, while the
zeroth power on an ambient wire would retain unused dimensions.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel

open Matrix
open scoped MatrixOrder ComplexOrder

variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]


open scoped Kronecker

def paired (A B : Matrix X Z ℂ) : Matrix (X × X) (Z × Z) ℂ :=
  A ⊗ₖ (Bᴴ)ᵀ

omit [Fintype X] [Fintype Z] in
theorem paired_star (A B : Matrix X Z ℂ) : (paired A B)ᴴ = paired Aᴴ Bᴴ := by
  ext i j
  simp [paired]

omit [Fintype X] [Fintype L] in
theorem paired_mul (A B : Matrix X Z ℂ) (C D : Matrix Z L ℂ) :
    paired A B * paired C D = paired (A * C) (B * D) := by
  rw [paired,paired,← Matrix.mul_kronecker_mul,paired,Matrix.conjTranspose_mul,Matrix.transpose_mul]

omit [Fintype X] in
theorem paired_action (A B : Matrix X Z ℂ) (D : Op Z) :
    paired A B *ᵥ pack D = pack (A * D * Bᴴ) := by
  funext ⟨i,j⟩
  change (∑ p : Z × Z, paired A B (i,j) p * D p.1 p.2) = (A * D * Bᴴ) i j
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [paired,Matrix.kronecker_apply,Matrix.transpose_apply,Matrix.mul_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype X] in
theorem paired_expand (A : Matrix X Z ℂ) (D : Op Z) :
    paired A A *ᵥ pack D = pack (expand A D) := paired_action A A D

omit [Fintype Z] in
theorem paired_isometry [DecidableEq Z] {A : Matrix X Z ℂ} (h : Aᴴ * A = 1) :
    (paired A A)ᴴ * paired A A = 1 := by
  rw [paired_star,paired_mul,h,paired,Matrix.conjTranspose_one,Matrix.transpose_one,
    Matrix.one_kronecker_one]

theorem expanded_action (A : Matrix X Z ℂ) (M : Op (Z × Z)) (D : Op X) :
    action (expand (paired A A) M) D = expand A (action M (expand Aᴴ D)) := by
  rw [action,expand,← Matrix.mulVec_mulVec,paired_star,paired_expand,
    ← Matrix.mulVec_mulVec,← show pack (action M (expand Aᴴ D)) =
      M *ᵥ pack (expand Aᴴ D) from LinearEquiv.apply_symm_apply pack _,paired_expand,
    LinearEquiv.symm_apply_apply]

/-- Coordinate permutation converting a joint Gram array to its map. -/
def network (R : Op (X × Y)) : Matrix (X × X) (Y × Y) ℂ :=
  Matrix.of fun p q => R (p.1,q.1) (p.2,q.2)

omit [Fintype X] in
theorem network_action (V : K → Matrix X Y ℂ) (D : Op Y) :
    network (choi V) *ᵥ pack D = pack (applyK V D) := by
  rw [← contraction_choi]
  funext ⟨i,j⟩
  change (∑ p : Y × Y, choi V (i,p.1) (j,p.2) * D p.1 p.2) =
    (∑ b, ∑ a, choi V (i,a) (j,b) * D a b)
  rw [Fintype.sum_prod_type,Finset.sum_comm]

omit [Fintype X] [Fintype Y] in
theorem network_adj (V : K → Matrix X Y ℂ) :
    network (choi (adj V)) = (network (choi V))ᴴ := by
  ext i j
  simp [network,choi,adj,star_sum,mul_comm]

variable [DecidableEq X] [DecidableEq Y]

def forwardMatrix (V : K → Matrix X Y ℂ) :=
  paired (normalizer V) (normalizer V) * network (choi V)

def returnMatrix (V : K → Matrix X Y ℂ) :=
  forwardMatrix V * forwardMatrix (adj V)

theorem forward_action (V : K → Matrix X Y ℂ) (D : Op Y) :
    forwardMatrix V *ᵥ pack D = pack (ambientPhi V D) := by
  rw [forwardMatrix,← Matrix.mulVec_mulVec,network_action,paired_action,normalizer_star]
  rfl

theorem return_action (V : K → Matrix X Y ℂ) (D : Op X) :
    action (returnMatrix V) D = ambientS V D := by
  rw [action,returnMatrix,← Matrix.mulVec_mulVec,forward_action,forward_action,
    LinearEquiv.symm_apply_apply]
  rfl

theorem return_formula (V : K → Matrix X Y ℂ) :
    returnMatrix V = paired (normalizer V) (normalizer V) * network (choi V) *
      (paired (normalizer (adj V)) (normalizer (adj V)) * (network (choi V))ᴴ) := by
  rw [returnMatrix,forwardMatrix,forwardMatrix,network_adj]

namespace Compression
variable [DecidableEq Z] [DecidableEq L]
variable {A : Matrix X Z ℂ} {B : Matrix Y L ℂ} {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

theorem matrix_eq (c : Compression V W A B) :
    returnMatrix V = expand (paired A A) (matrixAt pack (linear W)) := by
  apply action_injective
  intro D
  rw [return_action,c.round_trip,expanded_action,action_matrixAt]
  rfl

theorem positive_return (c : Compression V W A B) {n : ℕ} (hn : 0 < n) :
    returnMatrix V ^ n = expand (paired A A) (matrixAt pack (linear W ^ n)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [c.matrix_eq,expand_pow (paired_isometry c.first),matrixAt_powers]

end Compression
end Holant.Channel