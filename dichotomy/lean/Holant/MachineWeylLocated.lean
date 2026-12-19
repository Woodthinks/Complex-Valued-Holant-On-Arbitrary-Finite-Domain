import Holant.MachineWeylResidue
import Holant.ClassicalFiniteMenu
import Holant.ClassicalFinitePauli

/-! In a calibrated registered frame, the actual line projectors have a
uniform algebraic entry menu and support the additive Weyl chart.
The rank-one projector is independent of the unit phase used to locate
its representing matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli.Projective

open Matrix Channel Gauge Oracle.Chart
open scoped Classical

variable {X G : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype G] [AddCommGroup G]
  (T : Projective X G)

def projectorMenu (M : FiniteForm.Menu) (d : ℕ) : FiniteForm.Menu :=
  (M.mul M.conjugate).div (FiniteForm.Menu.ranks d)

omit [Nonempty X] in
theorem located_projector {M : FiniteForm.Menu} {V : Rot X} {c : G → ℂ}
    (h : T.Located M V c) {d : ℕ} (hd : Fintype.card X ≤ d) (i : G) (x y : X × X) :
    T.changed V.val V.valᴴ i x y ∈ (projectorMenu M d).values := by
  let A := V.val * (c i • T.U i) * V.valᴴ
  let B := V.val * T.U i * V.valᴴ
  have hAB : A = c i • B := by simp only [A,B,Matrix.mul_smul,Matrix.smul_mul]
  have e := (T.moved_pair i (rot_right V) (rot_left V)).rep
  have hDual : (V.valᴴ)ᵀ * T.dualLine i * V.valᵀ = Bᴴᵀ := by
    simp only [B,dualLine,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.transpose_mul,Matrix.mul_assoc]
  change T.changed V.val V.valᴴ i = _ at e
  rw [hDual] at e
  have e' : T.changed V.val V.valᴴ i x y =
      (A x.1 x.2 * star (A y.1 y.2)) / (Fintype.card X : ℂ) := by
    rw [e]
    change (Fintype.card X : ℂ)⁻¹ * (B x.1 x.2 * star (B y.1 y.2)) = _
    have ea (u v : X) : A u v = c i * B u v := by
      have w := congrArg (fun M : Channel.Op X => M u v) hAB
      simpa only [Matrix.smul_apply,smul_eq_mul] using w
    rw [ea,ea,star_mul',div_eq_mul_inv]
    have hPhase := (h i).2.1
    calc
      _ = (star (c i) * c i) * ((B x.1 x.2 * star (B y.1 y.2)) * (Fintype.card X : ℂ)⁻¹) := by
        rw [hPhase,one_mul,mul_comm]
      _ = _ := by ring
  rw [e']
  exact ⟨_,⟨_,(h i).2.2.2 _ _,_,⟨_,(h i).2.2.2 _ _,rfl⟩,rfl⟩,_,⟨_,hd,rfl⟩,rfl⟩

theorem located_applicable (V : Rot X) {d : ℕ} (hd : Fintype.card X ≤ d) :
    Oracle.Chart.Weyl.Applicable d (T.changed V.val V.valᴴ) := by
  let M := T.planes
  obtain ⟨W⟩ := T.realization M
  exact ⟨M.T,M.L,_,_,_,_,_,W.sizes.1.le.trans hd,W.sizes.2.le.trans hd,_,_,_,W.gauge (rot_right V) (rot_left V)⟩

end Holant.Pauli.Projective
