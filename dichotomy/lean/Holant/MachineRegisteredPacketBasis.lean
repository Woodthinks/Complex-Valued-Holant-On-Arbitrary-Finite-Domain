import Holant.MachineRegisteredReducedPacket

/-! The trace-dual criterion over the residue field. The representative
at each letter may have been independently rescaled. -/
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

include T in
theorem residue_trace_basis (U V : G → Matrix X X K)
    (inverse : ∀ a,V a * U a = 1)
    (unitDim : (Fintype.card X : K) ≠ 0)
    (orth : ∀ a b,a ≠ b → trace (V a * U b) = 0) :
    (∀ A : Matrix X X K,∃ f : G → K,A = ∑ a,f a • U a) ∧
    (∀ a b,(∃ z : K,V a * U b = z • (1 : Matrix X X K)) → a = b) := by
  constructor
  · have lin : LinearIndependent K U := by
      rw [Fintype.linearIndependent_iff]
      intro c h i
      have he := congrArg (fun A => trace (V i * A)) h
      simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,
        Matrix.mul_zero,Matrix.trace_zero,smul_eq_mul] at he
      rw [Finset.sum_eq_single i] at he
      · rw [inverse,Matrix.trace_one] at he
        exact (mul_eq_zero.mp he).resolve_right unitDim
      · intro j _ hj
        rw [orth i j hj.symm,mul_zero]
      exact fun h => (h (Finset.mem_univ i)).elim
    have size : Fintype.card G = Module.finrank K (Matrix X X K) := by
      rw [T.cardinality,Module.finrank_matrix,Module.finrank_self,mul_one,pow_two]
    let B := basisOfLinearIndependentOfCardEqFinrank lin size
    have letters (a) : B a = U a := by simp [B]
    intro A
    exact ⟨fun a => B.repr A a,by simpa only [letters] using (B.sum_repr A).symm⟩
  · rintro a b ⟨z,hz⟩
    by_contra diff
    have tr := orth a b diff
    rw [hz,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul] at tr
    have zero := (mul_eq_zero.mp tr).resolve_right unitDim
    have vanished := congrArg (fun A => U a * A) hz
    simp only [← Matrix.mul_assoc,mul_eq_one_comm.mp (inverse a),one_mul,zero,
      zero_smul,mul_zero] at vanished
    have bad := congrArg Matrix.trace (inverse b)
    rw [vanished,mul_zero,Matrix.trace_zero,Matrix.trace_one] at bad
    exact unitDim bad.symm

end Holant.Pauli.Projective
