import Holant.MachineRouteValuedDensity
import Holant.MachineScanSignal

/-! Recover the nonzero product-density scalar from its protected
whole-row pairing and the two endpoint projector traces. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix Chart Chart.Transfer Holant.Descent ClassicalSum.Cycle.Transition
open scoped Classical Kronecker

variable {D C Ω : Type} [Fintype D] [DecidableEq D] [Fintype C] [Field Ω]
  {ν : Place Ω} {p : ℕ} [CharP Ω p]
  {F : Matrix (D × D) C ℂ} {G : Matrix C (D × D) ℂ}
  {P Q : Matrix D D ℂ} {f : Matrix (D × D) C Ω} {g : Matrix C (D × D) Ω}
  {A B : Matrix D D Ω} {c : ℂ}

private theorem scalar_mul {z w : ℂ} {s t : Ω}
    (hz : Scalar ν z s) (hw : Scalar ν w t) : Scalar ν (z*w) (s*t) := by
  obtain ⟨a,ha,ra⟩ := hz
  obtain ⟨b,hb,rb⟩ := hw
  exact ⟨a*b,by rw [map_mul,ha,hb],by rw [map_mul,ra,rb]⟩

omit [DecidableEq D] in
/-- The scalar is reconstructed from the trace, whose actual lift is
the protected primal-dual row pairing. -/
theorem scalar_of_live_density_trace
    (hf : Along ν F f) (hg : Along ν G g) (hp : Along ν P A) (hq : Along ν Q B)
    (eq : F * G = c • (P ⊗ₖ Qᵀ))
    (supportA : Support A) (supportB : Support B) (live : (f*g).trace ≠ 0) :
    ∃ s : Ω,Scalar ν c s ∧ s ≠ 0 := by
  have ht : Scalar ν (F*G).trace (f*g).trace := (hf.mul hg).trace_pair
  have ha : Scalar ν P.trace A.trace := hp.trace_pair
  have hb : Scalar ν Q.trace B.trace := hq.trace_pair
  have hden := scalar_mul ha hb
  have dLive : A.trace * B.trace ≠ 0 := mul_ne_zero supportA.2 supportB.2
  have den : P.trace * Q.trace ≠ 0 := hden.source_ne dLive
  let s := (f*g).trace * (A.trace * B.trace)⁻¹
  have hs : Scalar ν ((F*G).trace * (P.trace * Q.trace)⁻¹) s :=
    scalar_mul ht (hden.inv dLive)
  have traced : (F*G).trace = c * (P.trace * Q.trace) := by
    rw [eq,Matrix.trace_smul]
    simp only [smul_eq_mul,Matrix.trace,Matrix.diag_apply,Matrix.kronecker_apply,
      Matrix.transpose_apply,Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_comm
  have source : (F*G).trace * (P.trace * Q.trace)⁻¹ = c := by
    rw [traced,mul_assoc,mul_inv_cancel₀ den,mul_one]
  refine ⟨s,source ▸ hs,?_⟩
  exact mul_ne_zero live (inv_ne_zero dLive)

/-- A protected complete pairing makes every nontrivial physical
product pair fail the numerical one-line test. -/
theorem not_oneLine_of_live_density_trace
    (hf : Along ν F f) (hg : Along ν G g) (hp : Along ν P A) (hq : Along ν Q B)
    (eq : F * G = c • (P ⊗ₖ Qᵀ)) (live : (f*g).trace ≠ 0)
    (idemP : P * P = P) (idemQ : Q * Q = Q)
    (dimension : 1 < P.rank) (positive : 0 < Q.rank) (large : Fintype.card D < p) :
    ¬OneLine f := by
  have supportA := support_of_valued_idempotent hp idemP (by omega) large
  have supportB := support_of_valued_idempotent hq idemQ positive large
  obtain ⟨s,scalar,nonzero⟩ := scalar_of_live_density_trace hf hg hp hq eq supportA supportB live
  exact not_oneLine_of_valued_product hf hg hp hq scalar nonzero eq idemP dimension large supportB

end Holant.Oracle.Transfer
