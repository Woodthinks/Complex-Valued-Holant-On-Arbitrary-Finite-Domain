import Holant.SharedRead
import Holant.ChannelExpansion

/-! Fixed operators of the normalized channel act on the unnormalized ket. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {X Y Z K L : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype K] [Fintype L]

variable [DecidableEq X] [DecidableEq Y]
    {V : K → Matrix X Y ℂ} {B : Op Y}

theorem Matched.moves (hm : Matched (choi V)) (h : Supported V)
    (hb : B.IsHermitian) (hc : Commute B (sigma (adj V))) :
    (phi V B).IsHermitian ∧ phi V B * sigma V = applyK V B ∧
      ∃ T : Op Y, T.IsHermitian ∧ ∀ k, phi V B * V k = V k * T := by
  have ha : (phi V B).IsHermitian := (phi_star B).symm.trans (congrArg (phi V) hb.eq)
  have he : Commute (phi V B) (sigma V) := hm.central h hc
  have hr : root (sigma V) * phi V B = phi V B * root (sigma V) := by
    rw [← powerAt_root h.target.posSemidef]
    exact powerAt_intertwine _ _ he.symm.eq _
  refine ⟨ha,?_,phi (adj V) (phi V B),?_,fun k => ?_⟩
  · have hg := gamma_phi h B
    rwa [gamma,hr,Matrix.mul_assoc,root_sq h.target.posSemidef] at hg
  · rw [Matrix.IsHermitian,← phi_star,ha.eq]
  have hp := projection_of_matched h hm
  have hx := phi_intertwines h
    ((idempotent_iff_range_fixed h.adjoint).mp (adjoint_idempotent h hp) (phi V B)) k
  have hy : phi V (phi (adj V) (phi V B)) = phi V B := by
    rw [← S_eq]
    exact (idempotent_iff_range_fixed h).mp hp B
  rw [hy] at hx
  have hz : root (sigma V) * normalized V k = V k := by
    rw [normalized,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (root_det h.target),Matrix.one_mul]
  rw [← hz,← Matrix.mul_assoc,← hr,Matrix.mul_assoc,hx,Matrix.mul_assoc]

end Holant.Channel
