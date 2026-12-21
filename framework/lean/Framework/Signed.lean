import Framework.RankDouble
import Framework.Phase

/-! The two-port encoding agrees with the signed block convention. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Framework.Realification
open Matrix

theorem local_pair (z : ℂ) (a b : Bool) :
    2 * (z * (v false a * v false b)).re = sign a * phi z a b := by
  rw [Wire.v_mul,plus,plus]
  cases a <;> cases b <;>
    simp [sign,phi,block,Complex.I_mul_I,div_eq_mul_inv,Complex.mul_re,Complex.mul_im] <;> ring

theorem rho_binary {D : Type} [Fintype D] [DecidableEq D] (A : Matrix D D ℂ)
    (x : Bool → D × Bool) :
    rho (fun y : Bool → D => A (y false) (y true)) x =
      signedBlock A (x false) (x true) := by
  rw [rho,Fintype.prod_bool,mul_comm (v false _),local_pair]
  simp [signedBlock,J,Phi]

theorem rank_signed {D E : Type} [Fintype D] [DecidableEq D] [Fintype E]
    (A : Matrix D E ℂ) : (signedBlock A).rank = 2 * A.rank := by
  rw [← Phi_rank]
  refine le_antisymm (Matrix.rank_mul_le_right _ _) ?_
  have h := Matrix.rank_mul_le_right (J D) (signedBlock A)
  rwa [signedBlock,← Matrix.mul_assoc,J_sq,Matrix.one_mul] at h

theorem pure_cycle {D : Type} [Fintype D] [DecidableEq D] (k : ℕ) :
    trace (J D ^ k) = (Fintype.card D : ℝ) * (1 + (-1)^k) := by
  rw [J,diagonal_pow,trace_diagonal,Fintype.sum_prod_type]
  simp [sign,add_comm,mul_add]

end Holant.Framework.Realification
