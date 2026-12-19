import Holant.SixRestriction
import Holant.SixBend
import Holant.SixChannel

/-! Restricting a split test to the occupied subspaces of both wires. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

variable {L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype L]
  [DecidableEq Z] [DecidableEq L] {A : Matrix X Z ℂ} {B : Matrix Y L ℂ}

omit [Fintype Z] in
theorem bar_isometry (ha : Aᴴ * A = 1) : ((Aᴴ)ᵀ)ᴴ * (Aᴴ)ᵀ = 1 := by
  have he : ((Aᴴ)ᵀ)ᴴ = Aᵀ := by ext; simp
  rw [he,← Matrix.transpose_mul,ha,Matrix.transpose_one]

theorem flat_restrict {M : Op (Z × L)}
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (ht : let T := flat (Channel.expand (A ⊗ₖ B) M); Passes (T * Tᴴ)) :
    Passes (flat M * (flat M)ᴴ) := by
  let W := (Aᴴ)ᵀ ⊗ₖ paired B B
  have he : Aᵀ * (Aᵀ)ᴴ = 1 := by
    rw [show (Aᵀ)ᴴ = (Aᴴ)ᵀ from by ext; simp,← Matrix.transpose_mul,ha,Matrix.transpose_one]
  have eq : let T := flat (Channel.expand (A ⊗ₖ B) M)
            T * Tᴴ = Channel.expand W (flat M * (flat M)ᴴ) := by
    dsimp only
    rw [flat_expand,Matrix.conjTranspose_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc _ Aᵀ,he,Matrix.mul_one,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc (flat M)]
    simp only [W,Channel.expand,Matrix.mul_assoc]
  apply passes_restrict (bar_isometry ha) (paired_isometry hb)
  rw [← eq]
  exact ht

namespace Rules
variable {R : Rules C D} {P : Placement C D X} {Q : Placement C D Y}
    [DecidableEq X] [DecidableEq Y] [Fintype K]
    {V : K → Matrix X Y ℂ} {W : K → Matrix Z L ℂ}

theorem active_test (h : R.tests) (hp : R.powers) (c : Compression V W A B)
    (hv : choi V ∈ R.atPort (P.pair Q)) (n : ℕ) (hn : 0 < n) :
    Marginal.Pass (Marginal.split (bend (linear W ^ n))) := by
  have hr : ∀ m : ℕ, returnMatrix V ^ m ∈ R.atPort (P.pair P.dual) := by
    intro m
    induction m with
    | zero => rw [pow_zero]; exact R.one
    | succ m ih => rw [pow_succ]; exact R.mul ih (R.transfer hp hv)
  have he := R.turn (hr n)
  rw [c.positive_return hn,shuffle_expand] at he
  have hs := flat_restrict c.first c.first (split_test h hp he)
  rw [split_bend] at hs
  exact (passes_choi_iff _).mp hs

end Rules
end Holant.Six
