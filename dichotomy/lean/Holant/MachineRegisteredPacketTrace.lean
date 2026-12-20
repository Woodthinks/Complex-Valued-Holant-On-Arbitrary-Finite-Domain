import Holant.MachineRegisteredReducedPacket

/-! The integral trace separates all characters after specialization. -/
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

theorem packet_dual (right : C * C' = 1) (left : C' * C = 1)
    (a : G) (U V : Matrix X X ν.A) (inverse : V * U = 1)
    (lead : ∃ c : ℂ,c ≠ 0 ∧ U.map ν.A.subtype * C = c • (C * T.U a)) :
    ∃ c : ℂ,c ≠ 0 ∧ U.map ν.A.subtype = c • (C * T.U a * C') ∧
      V.map ν.A.subtype = c⁻¹ • (C * (T.U a)ᴴ * C') := by
  obtain ⟨c,nz,eq⟩ := lead
  have first := congrArg (fun A => A * C') eq
  simp only [Matrix.smul_mul,Matrix.mul_assoc _ C C',right,mul_one] at first
  refine ⟨c,nz,first,?_⟩
  have pair : V.map ν.A.subtype * U.map ν.A.subtype = 1 := by
    rw [← Matrix.map_mul,inverse]
    exact map_one (ν.A.subtype.mapMatrix (m := X))
  refine left_inv_eq_right_inv pair ?_
  rw [first,Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ nz,one_smul,
    Matrix.mul_assoc _ C',← Matrix.mul_assoc C',← Matrix.mul_assoc C' C,left,
    one_mul,← Matrix.mul_assoc _ _ C',Matrix.mul_assoc C,
    mul_eq_one_comm.mp (T.unit a),mul_one,right]

theorem packet_trace (right : C * C' = 1) (left : C' * C = 1)
    (U V : G → Matrix X X ν.A) (inverse : ∀ a,V a * U a = 1)
    (lead : ∀ a,∃ c : ℂ,c ≠ 0 ∧ (U a).map ν.A.subtype * C = c • (C * T.U a))
    (a b : G) (diff : a ≠ b) :
    trace ((V a).map ν.reduce * (U b).map ν.reduce) = 0 := by
  obtain ⟨s,_,_,dual⟩ := T.packet_dual ν right left a _ _ (inverse a) (lead a)
  obtain ⟨t,_,first,_⟩ := T.packet_dual ν right left b _ _ (inverse b) (lead b)
  have zero : trace (V a * U b) = 0 := by
    apply ν.A.subtype_injective
    rw [AddMonoidHom.map_trace,Matrix.map_mul,dual,first,map_zero,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Matrix.trace_smul,
      Matrix.mul_assoc _ C',← Matrix.mul_assoc C',← Matrix.mul_assoc C' C,left,
      one_mul,← Matrix.mul_assoc _ _ C',Matrix.trace_mul_comm _ C',← Matrix.mul_assoc,
      ← Matrix.mul_assoc C' C,left,one_mul,T.orthogonal diff,smul_zero,smul_zero]
  rw [← Matrix.map_mul,← AddMonoidHom.map_trace ν.reduce,zero,map_zero]

end Holant.Pauli.Projective
