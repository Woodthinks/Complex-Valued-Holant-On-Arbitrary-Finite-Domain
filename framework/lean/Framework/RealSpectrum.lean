import Framework.RealCone
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef

/-! Powers of a normalized real Gram matrix converge to its upper
spectral projector. The statement keeps the whole eigenspace, even
for repeated singular values. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Euclidean
open Matrix Filter Topology
variable {D : Type} [Fintype D] [DecidableEq D]
variable {S : Submonoid (Matrix D D ℝ)} {A U : Matrix D D ℝ} {w : D → ℝ}

def mode (U : Matrix D D ℝ) (w : D → ℝ) := U * diagonal w * Uᵀ

structure Ortho (U : Matrix D D ℝ) : Prop where
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1

theorem gram_form (A : Matrix D D ℝ) :
    ∃ U, Ortho U ∧ ∃ w : D → ℝ, (∀ i, 0 ≤ w i) ∧ Aᵀ*A=mode U w := by
  have h : (Aᵀ*A).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self A
  let u := h.isHermitian.eigenvectorUnitary
  refine ⟨u.val,⟨?_,?_⟩,h.isHermitian.eigenvalues,h.eigenvalues_nonneg,?_⟩
  · simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using u.property.1
  · simpa only [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using u.property.2
  · simpa [Unitary.conjStarAlgAut_apply,star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,mode,u]
      using h.isHermitian.spectral_theorem

namespace Ortho

variable (o : Ortho U)
include o

theorem one : mode U 1 = 1 := by
  change U * diagonal (fun _ => (1 : ℝ)) * Uᵀ = 1
  rw [diagonal_one,mul_one,o.right]

theorem scalar (a : ℝ) : mode U (fun _ => a) = a • (1 : Matrix D D ℝ) := by
  rw [← o.one]
  rw [show (fun _ : D => a) = a • (1 : D → ℝ) by ext; simp]
  unfold mode
  rw [diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]

theorem mul (a b : D → ℝ) : mode U a * mode U b = mode U (a*b) := by
  unfold mode
  rw [← mul_assoc,← mul_assoc,Matrix.mul_assoc _ Uᵀ,o.left,mul_one,
    Matrix.mul_assoc U,diagonal_mul_diagonal]
  rfl

theorem pow (v : D → ℝ) (k : ℕ) : mode U v ^ k = mode U (v^k) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,o.one]
  | succ k ih => rw [pow_succ,ih,o.mul,pow_succ]

theorem diag (v : D → ℝ) : Uᵀ * mode U v * U = diagonal v := by
  unfold mode
  rw [← mul_assoc,← mul_assoc,o.left,one_mul,mul_assoc,o.left,mul_one]

theorem inj : Function.Injective (mode U) := by
  intro a b e
  funext i
  have s := o.diag a
  rw [e,o.diag] at s
  simpa using congrArg (fun M => M i i) s.symm

end Ortho

def peak (w : D → ℝ) (a : ℝ) := fun i => if w i = a then (1 : ℝ) else 0

theorem top_mem (h : Closed S) (o : Ortho U) (m : mode U w ∈ S)
    (pos : ∀ i, 0 ≤ w i) {a : ℝ} (p : 0 < a) (ub : ∀ i, w i ≤ a) :
    mode U (peak w a) ∈ S := by
  let v := a⁻¹ • w
  have t : Tendsto (fun n : ℕ => v^n) atTop (𝓝 (peak w a)) := by
    rw [tendsto_pi_nhds]
    intro i
    change Tendsto (fun n : ℕ => (a⁻¹ * w i)^n) atTop (𝓝 (if w i = a then 1 else 0))
    split
    · rename_i e
      simp only [e,inv_mul_cancel₀ p.ne',one_pow]
      exact tendsto_const_nhds
    · rename_i e
      apply tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg (inv_nonneg.mpr p.le) (pos _))
      rw [inv_mul_lt_iff₀ p,mul_one]
      exact lt_of_le_of_ne (ub i) e
  have c : Continuous (mode U) :=
    (continuous_const.matrix_mul continuous_id.matrix_diagonal).matrix_mul continuous_const
  have mem : mode U v ∈ S := by
    unfold v mode
    rw [diagonal_smul,Matrix.mul_smul,Matrix.smul_mul]
    exact h.scale _ m _
  apply h.closed.mem_of_tendsto ((c.tendsto _).comp t)
  exact Eventually.of_forall fun n => by
    change mode U (v ^ n) ∈ S
    rw [← o.pow]
    exact S.pow_mem mem n

end Holant.Framework.Euclidean
