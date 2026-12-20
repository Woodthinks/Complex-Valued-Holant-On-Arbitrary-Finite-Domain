import Holant.MachineRegisteredProductRangeRead

/-! Replay a bounded physical prefix fold as a finite sequence of
readable, same-place support projections. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Oracle.Chart.Transfer
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {D X : Type} [Fintype D] [DecidableEq D] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x)) (n : ℕ)
  (A B : ℕ → X → Channel.Op (D × D))
  (positiveA : ∀ k,k ≤ n → ∀ x,(A k x).PosSemidef)
  (positiveB : ∀ k,k < n → ∀ x,(B k x).PosSemidef)
  (initial : ∀ x,Matrix (D × D) (D × D) (K x))
  (readInitial : MatRead enc e initial)
  (alongInitial : ∀ x,Along (place x) (A 0 x)
    ((algebraMap (K x) (L x)).mapMatrix (initial x)))
  (stage : ℕ → ∀ x,Matrix (D × D) (D × D) (K x))
  (readStage : ∀ k,k < n → MatRead enc e (stage k))
  (alongStage : ∀ k,k < n → ∀ x,Along (place x) (B k x)
    ((algebraMap (K x) (L x)).mapMatrix (stage k x)))
  (support : ℕ → X → Channel.Op (D × D))
  (positiveSupport : ∀ k,k < n → ∀ x,(support k x).PosSemidef)
  (idempotentSupport : ∀ k,k < n → ∀ x,support k x * support k x = support k x)
  (c : ℕ → X → ℂ) (u : ℕ → ∀ x,K x)
  (readScalar : ∀ k,k < n → e.Item false (fun _ => True) enc (u k))
  (live : ∀ k,k < n → ∀ x,u k x ≠ 0)
  (scalar : ∀ k,k < n → ∀ x,Scalar (place x) (c k x) (algebraMap (K x) (L x) (u k x)))
  (formula : ∀ k,k < n → ∀ x,Pauli.Link.fuse (A k x ⊗ₖ B k x) *
      (Pauli.Link.fuse (A k x ⊗ₖ B k x))ᴴ = c k x • support k x)
  (next : ∀ k,k < n → ∀ x,A (k+1) x = Pauli.History.productRange (A k x) (B k x))

include ops positiveA positiveB readInitial alongInitial readStage alongStage positiveSupport idempotentSupport readScalar live scalar formula next in
theorem productPrefix_read :
    ∀ k,k ≤ n → ∃ R : ∀ x,Matrix (D × D) (D × D) (K x),MatRead enc e R ∧
      ∀ x,Along (place x) (A k x) ((algebraMap (K x) (L x)).mapMatrix (R x)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨initial,readInitial,alongInitial⟩
  | succ k ih =>
    intro bound
    have before : k < n := by omega
    obtain ⟨R,readR,alongR⟩ := ih (by omega)
    obtain ⟨T,readT,alongT⟩ := productRange_read ops place (A k) (B k)
      (positiveA k (by omega)) (positiveB k before) R (stage k) readR (readStage k before)
      alongR (alongStage k before) (support k) (positiveSupport k before) (idempotentSupport k before)
      (c k) (u k) (readScalar k before) (live k before) (scalar k before) (formula k before)
    refine ⟨T,readT,?_⟩
    intro x
    rw [next k before]
    exact alongT x

end Holant.Oracle.Chart.RegisteredArithmetic
