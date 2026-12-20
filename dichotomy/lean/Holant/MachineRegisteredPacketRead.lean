import Holant.MachineRegisteredPacketTrace

/-! The projector identity over the valuation ring after clearing
the dimension. It reduces exactly with the selected phase normalization. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section

namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Transfer
open scoped Classical

variable {X G K : Type} [Fintype X] [DecidableEq X]
  [Fintype G] [AddCommGroup G] [Field K]
  (T : Projective X G) (ν : Descent.Place K) {C C' : Op X}
  {P : G → Matrix (X × X) (X × X) K}

theorem packet_read [Nonempty X] (right : C * C' = 1) (left : C' * C = 1)
    (unitDim : (Fintype.card X : K) ≠ 0)
    (lines : ∀ a,Along ν (T.changed C C' a) (P a))
    (a : G) (U V : Matrix X X ν.A) (inverse : V * U = 1)
    (lead : ∃ c : ℂ,c ≠ 0 ∧ U.map ν.A.subtype * C = c • (C * T.U a)) :
    Seed.projector (U.map ν.reduce) (V.map ν.reduce) = P a := by
  obtain ⟨B,up,down⟩ := lines a
  obtain ⟨c,nz,first,last⟩ := T.packet_dual ν right left a U V inverse lead
  have pair := (T.moved_pair a right left).rep
  have dual : C'ᵀ * T.dualLine a * Cᵀ = (C * (T.U a)ᴴ * C')ᵀ := by
    simp only [dualLine,Matrix.transpose_mul,Matrix.mul_assoc]
  rw [dual] at pair
  have d : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine Matrix.ext fun i j => ?_
  have lift : (Fintype.card X : ν.A) * B i j = U i.1 i.2 * V j.2 j.1 := by
    apply ν.A.subtype_injective
    have coefficient := congrFun (congrFun (up.trans pair) i) j
    change ν.A.subtype (B i j) = (Fintype.card X : ℂ)⁻¹ *
      ((C * T.U a * C') i.1 i.2 * (C * (T.U a)ᴴ * C') j.2 j.1) at coefficient
    rw [map_mul,map_natCast,coefficient,mul_inv_cancel_left₀ d,map_mul]
    change _ = (U.map ν.A.subtype) i.1 i.2 * (V.map ν.A.subtype) j.2 j.1
    rw [first,last,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_mul_mul_comm,mul_inv_cancel₀ nz,one_mul]
  have e := congrArg ν.reduce lift
  rw [map_mul,map_natCast,map_mul] at e
  rw [← down]
  change (Fintype.card X : K)⁻¹ * ν.reduce (U i.1 i.2) * ν.reduce (V j.2 j.1) = ν.reduce (B i j)
  rw [mul_assoc,← e,inv_mul_cancel_left₀ unitDim]

end Holant.Pauli.Projective
