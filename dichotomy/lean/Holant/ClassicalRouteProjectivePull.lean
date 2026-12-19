import Holant.ClassicalRoutePassageCoefficients

/-! Transport the bounded powers of local phases through rectangular
pure prefixes, including the adjoint powers of the cut references. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Slot.Toral

open Matrix Holant.Channel
open scoped ComplexOrder

variable {X Y : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y] [DecidableEq Y]
  {A : Matrix X Y ℂ} {P S : Op X} {Q T : Op Y}

theorem Proportional.cancel_right (h : Proportional A) (e : P*A = S*A) : P = S := by
  have eq := congrArg (fun M => M*Aᴴ) e
  simp only [Matrix.mul_assoc,h.factor.2.1,Matrix.mul_smul,Matrix.mul_one] at eq
  exact smul_right_injective _ h.factor.1.ne' eq

omit [Nonempty X] in
theorem power_intertwiner (e : P*A = A*Q) (n : ℕ) : P^n*A = A*Q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ' Q,Matrix.mul_assoc,e,← Matrix.mul_assoc,ih,Matrix.mul_assoc,(Commute.refl Q).pow_left n |>.eq]

theorem Proportional.pull_power (hA : Proportional A) (e : P*A = A*Q) {n : ℕ}
    {c d : ℂ} (hQ : Q^n = c • T) (hS : S*A = d • (A*T)) (hd : d ≠ 0) :
    P^n = (c*d⁻¹) • S := by
  apply hA.cancel_right
  rw [power_intertwiner e,hQ,Matrix.mul_smul,Matrix.smul_mul,hS,smul_smul,
    mul_assoc,inv_mul_cancel₀ hd,mul_one]

theorem Proportional.adjoint_intertwiner (hA : Proportional A) {c : ℂ} (e : S*A = c • (A*T)) :
    Sᴴ * A = star c • (A * Tᴴ) := by
  have he := congrArg (fun M : Matrix X Y ℂ => A*Mᴴ*A) e
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul] at he
  rw [← Matrix.mul_assoc A Aᴴ Sᴴ,hA.factor.2.1,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,
    Matrix.mul_assoc A (Tᴴ*Aᴴ) A,Matrix.mul_assoc Tᴴ Aᴴ A,hA.factor.2.2,
    Matrix.mul_smul,Matrix.mul_one,Matrix.mul_smul,smul_comm (star c)] at he
  exact smul_right_injective _ hA.factor.1.ne' he

theorem Proportional.unit_line {B : Op X} (h : Proportional B) :
    ∃ b : (Op X)ˣ, (b : Op X) = B ∧ Bᴴ = normFactor B • (↑(b⁻¹) : Op X) := by
  let inv := (normFactor B)⁻¹ • Bᴴ
  have hi : B*inv = 1 := by
    rw [show inv = _ from rfl,Matrix.mul_smul,h.factor.2.1,smul_smul,inv_mul_cancel₀ h.factor.1.ne',one_smul]
  have hj : inv*B = 1 := by
    rw [show inv = _ from rfl,Matrix.smul_mul,h.factor.2.2,smul_smul,inv_mul_cancel₀ h.factor.1.ne',one_smul]
  let b : (Op X)ˣ := ⟨B,inv,hi,hj⟩
  refine ⟨b,rfl,?_⟩
  change Bᴴ = normFactor B • ((normFactor B)⁻¹ • Bᴴ)
  rw [smul_smul,mul_inv_cancel₀ h.factor.1.ne',one_smul]

end Holant.Pauli.Slot.Toral
