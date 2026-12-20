import Holant.MachineRegisteredReducedPacket

/-! Normalize the identity label before choosing the other reciprocal
representatives. This keeps the empty product literal in both fields. -/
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

private theorem zero_letter :
    ∃ d : ℂ,d ≠ 0 ∧ T.U 0 = d • (1 : Op X) := by
  obtain ⟨d,nz,eq⟩ := T.closed 0 0
  rw [zero_add] at eq
  have e := congrArg (fun A => (T.U 0)ᴴ * A) eq
  simp only [← Matrix.mul_assoc,T.unit,one_mul,Matrix.mul_smul] at e
  exact ⟨d,nz,e⟩

theorem packet_letter [Nonempty X] (right : C * C' = 1) (left : C' * C = 1)
    (lines : ∀ a,Along ν (T.changed C C' a) (P a)) (a : G) :
    ∃ U V : Matrix X X ν.A,(a = 0 → U = 1 ∧ V = 1) ∧ V * U = 1 ∧
      ∃ c : ℂ,c ≠ 0 ∧ U.map ν.A.subtype * C = c • (C * T.U a) := by
  by_cases zero : a = 0
  · subst a
    obtain ⟨d,nz,eq⟩ := T.zero_letter
    refine ⟨1,1,fun _ => ⟨rfl,rfl⟩,one_mul _,d⁻¹,inv_ne_zero nz,?_⟩
    have map1 : (1 : Matrix X X ν.A).map ν.A.subtype = 1 :=
      map_one (ν.A.subtype.mapMatrix (m := X))
    rw [map1,one_mul,eq,Matrix.mul_smul,mul_one,inv_smul_smul₀ nz]
  · have src : Relay.Source ν.A.subtype ν.reduce (RingHom.id K) (T.changed C C' a) (P a) :=
      lines a
    obtain ⟨p⟩ := Weyl.Pair.integral ν (T.moved_pair a right left) src
    have e := congrArg Matrix.transpose p.inverse
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_one] at e
    exact ⟨p.first,p.lastᵀ,fun eq => (zero eq).elim,e,p.phase,p.phase.ne_zero,
      by rw [p.up,Matrix.smul_mul,Matrix.mul_assoc _ C' C,left,mul_one]⟩

end Holant.Pauli.Projective
