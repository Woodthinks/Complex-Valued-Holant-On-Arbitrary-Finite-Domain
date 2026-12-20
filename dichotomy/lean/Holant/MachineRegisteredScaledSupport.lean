import Holant.MachineRegisteredSupportRead
import Holant.ClassicalSectorPowerScaling

/-! A scalar multiple of a projection has a directly computable
support when that scalar is a unit at the common place. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Channel Pauli Descent
open scoped Classical MatrixOrder ComplexOrder

variable {A K : Type} [Fintype A] [Field K] {v : Place K}
  {P : Matrix A A ℂ} {M : Matrix A A K} {c : ℂ} {u : K}

omit [Fintype A] in
theorem unscale (matrix : Along v (c • P) M) (scalar : Scalar v c u) (live : u ≠ 0) :
    Along v P (u⁻¹ • M) := by
  have cLive : c ≠ 0 := scalar.source_ne live
  have h := matrix.smul (scalar.inv live)
  simpa [smul_smul,inv_mul_cancel₀ cLive] using h

theorem support_of_scaled_projection (matrix : Along v (c • P) M)
    (scalar : Scalar v c u) (live : u ≠ 0)
    (positive : P.PosSemidef) (idempotent : P * P = P)
    (gramPositive : (c • P).PosSemidef) :
    Along v (powerAt gramPositive 0) (u⁻¹ • M) := by
  have cLive : c ≠ 0 := scalar.source_ne live
  have support : SupportOf P P := ⟨positive.isHermitian.eq,idempotent,fun _ zero => zero⟩
  have eq : powerAt gramPositive 0 = P := by
    rw [Pauli.powerAt_zero_smul positive cLive gramPositive,← support.eq_powerAt positive]
  rw [eq]
  exact matrix.unscale scalar live

end Holant.Oracle.Chart.Transfer.Along

namespace Holant.Oracle.Chart.Images
open Matrix Channel Pauli Descent Oracle.Chart.Transfer
open scoped Classical MatrixOrder ComplexOrder

variable {X A : Type} [Fintype A] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x)) (P : X → Matrix A A ℂ)
  (M : ∀ x,Matrix A A (K x)) (read : MatRead enc e M)
  (c : X → ℂ) (u : ∀ x,K x) (readScalar : e.Item false (fun _ => True) enc u)
  (live : ∀ x,u x ≠ 0)
  (matrix : ∀ x,Along (place x) (c x • P x)
    ((algebraMap (K x) (L x)).mapMatrix (M x)))
  (scalar : ∀ x,Scalar (place x) (c x) (algebraMap (K x) (L x) (u x)))
  (positive : ∀ x,(P x).PosSemidef) (idempotent : ∀ x,P x * P x = P x)
  (gramPositive : ∀ x,(c x • P x).PosSemidef)

include ops read readScalar live matrix scalar positive idempotent in
/-- Read the physical support by one field inverse and one scalar
matrix multiplication, preserving its exact value in the common place. -/
theorem scaled_projection_support_read :
    ∃ Q : ∀ x,Matrix A A (K x),MatRead enc e Q ∧
      ∀ x,Along (place x) (powerAt (gramPositive x) 0)
        ((algebraMap (K x) (L x)).mapMatrix (Q x)) := by
  let Q x := (u x)⁻¹ • M x
  refine ⟨Q,MatRead.smul ops read (ops.inv readScalar),?_⟩
  intro x
  have nonzero : algebraMap (K x) (L x) (u x) ≠ 0 :=
    (map_ne_zero (algebraMap (K x) (L x))).mpr (live x)
  have h := (matrix x).support_of_scaled_projection (scalar x) nonzero
    (positive x) (idempotent x) (gramPositive x)
  have eq : (algebraMap (K x) (L x)).mapMatrix (Q x) =
      (algebraMap (K x) (L x) (u x))⁻¹ • (algebraMap (K x) (L x)).mapMatrix (M x) := by
    ext a b
    change algebraMap (K x) (L x) (Q x a b) = _ * algebraMap (K x) (L x) (M x a b)
    unfold Q
    rw [Matrix.smul_apply,smul_eq_mul,map_mul,map_inv₀]
  rw [eq]
  exact h

end Holant.Oracle.Chart.Images
