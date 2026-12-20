import Holant.ClassicalRegisteredTracePair
import Holant.ClassicalRouteVisitComparison
import Holant.MachineRouteDoubleCorner

/-! Compress a closed transfer in a single slot before picking a
projective representative. This gives reciprocal factors over the
residue field even when individual path factors have denominators. -/
set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Oracle.Transfer
open scoped Classical

variable {X A K : Type} [Fintype X] [Fintype A] [Field K]
  {ν : Descent.Place K} {P : Matrix X X ℂ} {P' : Matrix X X K}
  {s : SlotLift P A} {t : SlotLift P' A} {M N : Matrix A A ℂ}

private theorem compress_bridge (s : SlotLift P A) (M N : Matrix A A ℂ) :
    between s.V s.U * C (s.bridge s M N) (s.bridge s N M) * between s.U s.V =
      C (C M N) (C N M) := by
  change between s.V s.U * between (s.bridge s M N) (s.bridge s N M) *
    between s.U s.V = _
  rw [between_mul,between_mul]
  simp only [SlotLift.bridge,Matrix.mul_assoc]
  rw [s.inverse,Matrix.mul_one,← Matrix.mul_assoc s.V s.U,s.inverse,Matrix.one_mul,
    ← Matrix.mul_assoc s.V s.U,s.inverse,Matrix.one_mul,Matrix.mul_one]
  rfl

omit [Fintype A] in
private theorem scale_between (M N : Matrix A A ℂ) {c : ℂ} (live : c ≠ 0) :
    between (c • M) (c⁻¹ • N) = between M N := by
  ext u v
  change c * M u.1 v.1 * (c⁻¹ * N v.2 u.2) = M u.1 v.1 * N v.2 u.2
  rw [mul_mul_mul_comm,mul_inv_cancel₀ live,one_mul]

theorem Along.slot_conjugation [Nonempty A] {R : MapOn X K}
    (h : Along ν (C (s.bridge s M N) (s.bridge s N M)) R)
    (primal : Along ν s.U t.U) (dual : Along ν s.V t.V)
    (right : M * N = 1) (left : N * M = 1) :
    ∃ B D : Matrix A A K, B * D = 1 ∧ D * B = 1 ∧
      R = C (t.bridge t B D) (t.bridge t D B) := by
  have cmp := ((dual.between_pair primal).mul h).mul (primal.between_pair dual)
  rw [compress_bridge] at cmp
  obtain ⟨_,single⟩ := cmp.single_of_double right
  obtain ⟨c,live,B,D,fwd,back⟩ := single.split_conjugation right
  have f := fwd.mul back
  have b := back.mul fwd
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,mul_inv_cancel₀ live,one_smul,right] at f
  rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ live,one_smul,left] at b
  have transfer := Along.slot_bridge_pair primal dual primal dual fwd back
  have other : between (c⁻¹ • N) (c • M) = between N M := by
    simpa only [inv_inv] using scale_between N M (inv_ne_zero live)
  simp only [SlotLift.bridge,scale_between M N live,other] at transfer
  exact ⟨B,D,f.functional Along.one,b.functional Along.one,h.functional transfer⟩

end Holant.Oracle.Chart.Transfer
