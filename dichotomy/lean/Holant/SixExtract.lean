import Holant.SixOrtho
import Holant.SixArms

/-! The weighted partial exchange associated with a matched marginal is
itself a physical return. Its weights depend only on the dimensions. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

variable {n : ℕ} {a b : Fin n → ℕ}

def exchange (a b : Fin n → ℕ) (U : Matrix X (Arms a b) ℂ) :=
  Channel.expand (U ⊗ₖ U) (crossing a b)

variable [Fintype X] [Fintype Y]

theorem unit_frame {I : Type} [Fintype I] [DecidableEq I] (F : Frame X I) (i j : I) :
    Channel.expand F.columnsMatrix (Matrix.single i j 1) = F.unit i j := by
  ext x y
  simp [Channel.expand,Matrix.mul_apply,Frame.columnsMatrix,Frame.unit_apply,Matrix.single_apply,
    ite_and,mul_ite,ite_mul]

set_option maxHeartbeats 900000 in
theorem swap_frame (M : Blocks X Y) :
    exchange M.a M.b M.L.columnsMatrix = shuffle M.projector := by
  simp only [exchange,crossing,expand_sum,expand_scalar,expand_pair,leg,unit_frame,
    Blocks.projector,shuffle_sum,shuffle_smul,shuffle_outer,M.shared_adj]
  rfl

theorem Rules.extract {R : Rules C D} {P : Placement C D X} {Q : Placement C D Y}
    (hp : R.powers) {M : Blocks X Y} (hv : M.rho ∈ R.atPort (P.pair Q)) :
    exchange M.a M.b M.L.columnsMatrix ∈ R.atPort (P.pair P) := by
  have he := R.transfer hp (V := M.kraus) hv
  have hq := R.mul he (R.adj he)
  have hs := M.projector_support.eq_powerAt
    (Matrix.posSemidef_self_mul_conjTranspose (returnMatrix M.kraus))
  rw [swap_frame,hs]
  exact R.turn (hp _ hq 0)

theorem join_eq {U V : Matrix X (Arms a b) ℂ} :
    exchange a b U * exchange a b V =
      (U ⊗ₖ U) * joined (Uᴴ * V) * (V ⊗ₖ V)ᴴ := by
  simp only [exchange,Channel.expand,joined,Matrix.conjTranspose_kronecker,
    Matrix.mul_kronecker_mul,Matrix.mul_assoc]

end Holant.Six
