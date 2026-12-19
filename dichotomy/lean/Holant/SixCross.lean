import Holant.SixExtract
import Holant.SixSplit

/-! Restriction with independent frames on input and output. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

section
variable [Fintype X] [Fintype Y]
variable {A : Type} [Fintype A] {B : Type} [Fintype B]

omit [Fintype X] [Fintype Y] in
theorem flat_cross (U W : Matrix X A ℂ) (V J : Matrix Y B ℂ) (M : Op (A × B)) :
    flat ((U ⊗ₖ V) * M * (W ⊗ₖ J)ᴴ) = ((Wᴴ)ᵀ ⊗ₖ paired V J) * flat M * Uᵀ := by
  ext ⟨x,y,z⟩ i
  simp only [flat,paired,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.transpose_apply,Finset.sum_mul]
  conv => lhs; rw [Finset.sum_comm]
  simp only [Fintype.sum_prod_type,Matrix.kronecker_apply,Matrix.transpose_apply,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [star_mul]
  ring




end

variable [Fintype X] [Fintype Z] [DecidableEq Z]

theorem cross_restrict {M : Op (Z × Z)}
    {A B : Matrix X Z ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (ht : let T := flat ((A ⊗ₖ A) * M * (B ⊗ₖ B)ᴴ); Passes (T * Tᴴ)) :
    Passes (flat M * (flat M)ᴴ) := by
  let W := (Bᴴ)ᵀ ⊗ₖ paired A B
  have he : Aᵀ * (Aᵀ)ᴴ = 1 := by
    rw [show (Aᵀ)ᴴ = (Aᴴ)ᵀ from by ext; simp,← Matrix.transpose_mul,ha,Matrix.transpose_one]
  have eq : let T := flat ((A ⊗ₖ A) * M * (B ⊗ₖ B)ᴴ)
            T * Tᴴ = Channel.expand W (flat M * (flat M)ᴴ) := by
    dsimp only
    rw [flat_cross,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Aᵀ,he,Matrix.mul_one,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc (flat M)]
    simp only [W,Channel.expand,Matrix.mul_assoc]
  apply passes_restrict (bar_isometry hb) (iso_pair ha (bar_isometry hb))
  change Passes (Channel.expand W (flat M * (flat M)ᴴ))
  rw [← eq]
  exact ht



theorem Rules.exchange_test {n : ℕ} {a b : Fin n → ℕ}
    {R : Rules C D} (h : R.tests) (hp : R.powers) {P : Placement C D X}
    {U V : Matrix X (Arms a b) ℂ}
    (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (hu' : exchange a b U ∈ R.atPort (P.pair P))
    (hv' : exchange a b V ∈ R.atPort (P.pair P)) :
    let F := flat (joined (Uᴴ * V)); Passes (F * Fᴴ) := by
  have he := R.mul hu' hv'
  rw [join_eq] at he
  exact cross_restrict hu hv (split_test h hp he)

end Holant.Six
