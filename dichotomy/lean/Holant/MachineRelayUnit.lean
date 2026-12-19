import Holant.MachineRelay
import Holant.MachineFuseThrough

/-!
# Complex transfer of the complete line resolution
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Relay
variable {X Y I J : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Fintype I] [AddCommGroup I] [Fintype J] [AddCommGroup J]
  (T : Projective X I) (V : Projective X J)

theorem line_of_multiple [Nonempty X] {i : I} {j : J} {c : ℂ}
    (e : V.U j = c • T.U i) : V.lineProjector j = T.lineProjector i := by
  have hh := V.unit j
  rw [e,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,T.unit,smul_smul] at hh
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  have hc : star c * c = 1 := by
    simpa using congrArg (fun A : Op X => A x x) hh
  rw [lineProjector,lineProjector,e]
  apply congrArg (_ • ·)
  change vecMulVec (pack (c • T.U i)) (star (pack (c • T.U i))) = _
  rw [map_smul,star_smul]
  ext
  simp only [outer,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul]
  rw [mul_mul_mul_comm,mul_comm c (star c),hc,one_mul]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem turn_adj (W : Matrix X Y ℂ) :
    Relay.turn Wᵀ Wᴴᵀ = (Relay.turn W Wᴴ)ᴴ := by
  ext ⟨a,b⟩ ⟨i,j⟩
  simp [Relay.turn,mul_comm]

theorem partner_projection (W : Matrix X Y ℂ) (hu : W * Wᴴ = 1) (hv : Wᴴ * W = 1)
    (i : I) : (T.partner hu hv).lineProjector i = pass W Wᴴ (T.lineProjector i) := by
  have hc : (Fintype.card X : ℂ) = (Fintype.card Y : ℂ) := by
    have e := Matrix.trace_mul_comm W Wᴴ
    rwa [hu,hv,Matrix.trace_one,Matrix.trace_one] at e
  have hr : Relay.turn W Wᴴ *ᵥ pack (T.U i) = pack ((T.partner hu hv).U i) :=
    transfer W Wᴴ (T.U i)
  rw [lineProjector,lineProjector,hc,pass,turn_adj,Matrix.mul_smul,Matrix.smul_mul,
    outer,outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hr]

theorem jump {W : Matrix X Y ℂ} {c : ℂ} (hc : c ≠ 0)
    (hu : (c • W) * (c • W)ᴴ = 1) (hv : (c • W)ᴴ * (c • W) = 1)
    (i : I) : (T.partner hu hv).lineProjector i =
      pass W ((star c * c) • Wᴴ) (T.lineProjector i) := by
  rw [partner_projection,Matrix.conjTranspose_smul]
  have e := Relay.same W ((star c * c) • Wᴴ) (T.lineProjector i) (mul_inv_cancel₀ hc)
  rw [smul_smul,mul_left_comm,inv_mul_cancel₀ hc,mul_one] at e
  exact e

end Holant.Pauli.Projective
