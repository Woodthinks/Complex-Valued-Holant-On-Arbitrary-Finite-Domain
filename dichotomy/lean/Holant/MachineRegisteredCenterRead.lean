import Holant.MachineRegisteredCenterArithmetic

/-! Compute both support steps of the uniform RPR center over the
working field from the physical input and its integral adjoint. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer
open scoped Classical MatrixOrder ComplexOrder

theorem along_powerAt_decidable {A K : Type} [Fintype A] [Field K] {v : Place K}
    {d₁ d₂ : DecidableEq A} {M : Channel.Op A} {N : Matrix A A K}
    {positive : M.PosSemidef} {t : ℝ} (h : Along v (@powerAt A _ d₁ M positive t) N) :
    Along v (@powerAt A _ d₂ M positive t) N :=
  (Subsingleton.elim d₁ d₂) ▸ h

variable {D X : Type} [Fintype D] [DecidableEq D] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x))
  (physical : X → Channel.Op ((D × D) × (D × D)))
  (physicalPositive : ∀ x,(physical x).PosSemidef)
  (forward backward : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x))
  (readForward : MatRead enc e forward) (readBackward : MatRead enc e backward)
  (alongForward : ∀ x,Along (place x) (physical x)
    ((algebraMap (K x) (L x)).mapMatrix (forward x)))
  (alongBackward : ∀ x,Along (place x) (physical x)ᴴ
    ((algebraMap (K x) (L x)).mapMatrix (backward x)))
  (P₀ P₁ : X → Channel.Op ((D × D) × (D × D)))
  (positive₀ : ∀ x,(P₀ x).PosSemidef) (positive₁ : ∀ x,(P₁ x).PosSemidef)
  (idempotent₀ : ∀ x,P₀ x * P₀ x = P₀ x) (idempotent₁ : ∀ x,P₁ x * P₁ x = P₁ x)
  (c₀ c₁ : X → ℂ) (u₀ u₁ : ∀ x,K x)
  (read₀ : e.Item false (fun _ => True) enc u₀) (read₁ : e.Item false (fun _ => True) enc u₁)
  (live₀ : ∀ x,u₀ x ≠ 0) (live₁ : ∀ x,u₁ x ≠ 0)
  (scalar₀ : ∀ x,Scalar (place x) (c₀ x) (algebraMap (K x) (L x) (u₀ x)))
  (scalar₁ : ∀ x,Scalar (place x) (c₁ x) (algebraMap (K x) (L x) (u₁ x)))
  (formula₀ : ∀ x,Pauli.UniformCenter.rangeGram (physical x) = c₀ x • P₀ x)
  (formula₁ : ∀ x,Pauli.UniformCenter.centerGram (physical x) = c₁ x • P₁ x)

include ops readForward readBackward alongForward alongBackward positive₀ positive₁ idempotent₀ idempotent₁ read₀ read₁ live₀ live₁ scalar₀ scalar₁ formula₀ formula₁ in
theorem uniform_center_read :
    ∃ Q : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x),
      MatRead enc e Q ∧ ∀ x,Along (place x)
        (Pauli.UniformCenter.center (physical x) (physicalPositive x))
        ((algebraMap (K x) (L x)).mapMatrix (Q x)) := by
  let gram₀ := numericalRangeGram forward backward
  have readGram₀ : MatRead enc e gram₀ := numericalRangeGram_read ops forward backward readForward readBackward
  have alongGram₀ (x : X) : Along (place x) (c₀ x • P₀ x)
      ((algebraMap (K x) (L x)).mapMatrix (gram₀ x)) := by
    rw [← formula₀ x]
    exact numericalRangeGram_along place physical forward backward alongForward alongBackward x
  have positiveGram₀ (x : X) : (c₀ x • P₀ x).PosSemidef := by
    rw [← formula₀ x]
    exact Pauli.UniformCenter.rangeGram_positive _
  obtain ⟨U,readU,alongU⟩ := Images.scaled_projection_support_read ops place P₀ gram₀ readGram₀
    c₀ u₀ read₀ live₀ alongGram₀ scalar₀ positive₀ idempotent₀ positiveGram₀
  have alongRange (x : X) : Along (place x) (Pauli.UniformCenter.rangeSupport (physical x))
      ((algebraMap (K x) (L x)).mapMatrix (U x)) := by
    have eq := Pauli.History.power_eq (positiveGram₀ x)
      (Pauli.UniformCenter.rangeGram_positive (physical x)) (formula₀ x).symm 0
    rw [Pauli.UniformCenter.rangeSupport,← eq]
    exact along_powerAt_decidable (alongU x)
  let gram₁ := numericalCenterGram forward U
  have readGram₁ : MatRead enc e gram₁ := numericalCenterGram_read ops forward readForward U readU
  have alongGram₁ (x : X) : Along (place x) (c₁ x • P₁ x)
      ((algebraMap (K x) (L x)).mapMatrix (gram₁ x)) := by
    rw [← formula₁ x]
    exact numericalCenterGram_along place physical forward alongForward U alongRange x
  have positiveGram₁ (x : X) : (c₁ x • P₁ x).PosSemidef := by
    rw [← formula₁ x]
    exact Pauli.UniformCenter.centerGram_positive (physicalPositive x)
  obtain ⟨Q,readQ,alongQ⟩ := Images.scaled_projection_support_read ops place P₁ gram₁ readGram₁
    c₁ u₁ read₁ live₁ alongGram₁ scalar₁ positive₁ idempotent₁ positiveGram₁
  refine ⟨Q,readQ,?_⟩
  intro x
  have eq := Pauli.History.power_eq (positiveGram₁ x)
    (Pauli.UniformCenter.centerGram_positive (physicalPositive x)) (formula₁ x).symm 0
  rw [Pauli.UniformCenter.center,← eq]
  exact along_powerAt_decidable (alongQ x)

end Holant.Oracle.Chart.RegisteredArithmetic
