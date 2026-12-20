import Holant.MachineRegisteredFuseGram
import Holant.MachineRegisteredCenterRead

/-! One prefix step computes its fused Gram and normalizes its
scalar-projector support in the same working field. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {D X : Type} [Fintype D] [DecidableEq D] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x)) (A B : X → Channel.Op (D × D))
  (Apositive : ∀ x,(A x).PosSemidef) (Bpositive : ∀ x,(B x).PosSemidef)
  (P Q : ∀ x,Matrix (D × D) (D × D) (K x))
  (readP : MatRead enc e P) (readQ : MatRead enc e Q)
  (alongP : ∀ x,Along (place x) (A x) ((algebraMap (K x) (L x)).mapMatrix (P x)))
  (alongQ : ∀ x,Along (place x) (B x) ((algebraMap (K x) (L x)).mapMatrix (Q x)))
  (support : X → Channel.Op (D × D))
  (positive : ∀ x,(support x).PosSemidef) (idempotent : ∀ x,support x * support x = support x)
  (c : X → ℂ) (u : ∀ x,K x) (readScalar : e.Item false (fun _ => True) enc u)
  (live : ∀ x,u x ≠ 0)
  (scalar : ∀ x,Scalar (place x) (c x) (algebraMap (K x) (L x) (u x)))
  (formula : ∀ x,Pauli.Link.fuse (A x ⊗ₖ B x) * (Pauli.Link.fuse (A x ⊗ₖ B x))ᴴ =
    c x • support x)

include ops Apositive Bpositive readP readQ alongP alongQ positive idempotent readScalar live scalar formula in
theorem productRange_read :
    ∃ R : ∀ x,Matrix (D × D) (D × D) (K x),MatRead enc e R ∧
      ∀ x,Along (place x) (Pauli.History.productRange (A x) (B x))
        ((algebraMap (K x) (L x)).mapMatrix (R x)) := by
  let gram := numericalFuseGram P P Q Q
  have readGram : MatRead enc e gram := numericalFuseGram_read ops P P Q Q readP readP readQ readQ
  have alongGram (x : X) : Along (place x) (c x • support x)
      ((algebraMap (K x) (L x)).mapMatrix (gram x)) := by
    rw [← formula x]
    apply numericalFuseGram_along place A B P P Q Q alongP _ alongQ _ x
    · intro y
      rw [(Apositive y).isHermitian.eq]
      exact alongP y
    · intro y
      rw [(Bpositive y).isHermitian.eq]
      exact alongQ y
  have gramPositive (x : X) : (c x • support x).PosSemidef := by
    rw [← formula x]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  obtain ⟨R,readR,alongR⟩ := Images.scaled_projection_support_read ops place support gram readGram
    c u readScalar live alongGram scalar positive idempotent gramPositive
  refine ⟨R,readR,?_⟩
  intro x
  have eq := Pauli.History.power_eq (gramPositive x)
    (Matrix.posSemidef_self_mul_conjTranspose (Pauli.Link.fuse (A x ⊗ₖ B x))) (formula x).symm 0
  rw [Pauli.History.productRange,← eq]
  exact along_powerAt_decidable (alongR x)

end Holant.Oracle.Chart.RegisteredArithmetic
