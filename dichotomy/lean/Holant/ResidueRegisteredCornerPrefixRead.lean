import Holant.MachineRegisteredPrefixRead
import Holant.ResidueRegisteredCornerGram

/-! Instantiate the readable prefix fold with the actual two packet
corner states and their dimension-controlled fusion coefficients. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Holant.Oracle.Chart.Transfer UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {D X : Type} [Fintype D] [DecidableEq D] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x)) {p : X → ℕ} [∀ x,CharP (L x) (p x)]
  {I : X → Type} [∀ x,Fintype (I x)] [∀ x,DecidableEq (I x)] [∀ x,Nonempty (I x)]
  (lines : ∀ x,I x → Channel.Op (D × D))
  (sectors : ∀ x,Conditional.Sectors (lines x)) (traceOne : ∀ x i,Matrix.trace (lines x i) = 1)
  (small : ∀ x,Fintype.card (I x) < p x)
  (count : Counts enc (fun x => Fintype.card (I x)))
  (n : ℕ) (flags stages : ℕ → X → Bool)
  (tests : ∀ k,k < n → Tests enc (fun x => flags k x && stages k x))
  (next : ∀ k,k < n → ∀ x,flags (k+1) x = (flags k x || stages k x))
  (initial : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x))
  (readInitial : MatRead enc e initial)
  (alongInitial : ∀ x,Along (place x) (cornerState (lines x) (cornerWeight (I := I x)) (flags 0 x))
    ((algebraMap (K x) (L x)).mapMatrix (initial x)))
  (stage : ∀ (_ : ℕ) x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x))
  (readStage : ∀ k,k < n → MatRead enc e (stage k))
  (alongStage : ∀ k,k < n → ∀ x,Along (place x)
    (cornerState (lines x) (cornerWeight (I := I x)) (stages k x))
    ((algebraMap (K x) (L x)).mapMatrix (stage k x)))

include ops sectors traceOne small count stages tests next initial readInitial alongInitial stage readStage alongStage in
theorem corner_prefix_read :
    ∃ Q : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x),
      MatRead enc e Q ∧ ∀ x,Along (place x)
        (cornerState (lines x) (cornerWeight (I := I x)) (flags n x))
        ((algebraMap (K x) (L x)).mapMatrix (Q x)) := by
  let A k x := cornerState (lines x) (cornerWeight (I := I x)) (flags k x)
  let B k x := cornerState (lines x) (cornerWeight (I := I x)) (stages k x)
  let support k x := cornerState (lines x) (cornerWeight (I := I x)) (flags k x || stages k x)
  let c k x := cornerFusionScale (I := I x) (flags k x) (stages k x) *
    star (cornerFusionScale (I := I x) (flags k x) (stages k x))
  let u k x : K x := if flags k x && stages k x then 1 else (Fintype.card (I x) : K x)⁻¹ ^ 2
  have readU (k : ℕ) (hk : k < n) : e.Item false (fun _ => True) enc (u k) := by
    have dimension := ops.nat count
    have inverse := ops.inv dimension
    have squared := ops.mul inverse inverse
    exact (Index.Item.choose ((tests k hk).map (fun b => b = true)) ops.one squared).cong fun x => by
      cases h : flags k x <;> cases g : stages k x <;> simp [u,h,g,pow_two]
  have coefficient (k : ℕ) (hk : k < n) (x : X) :
      Scalar (place x) (c k x) (algebraMap (K x) (L x) (u k x)) ∧ u k x ≠ 0 := by
    have h := cornerFusion_scale_scalar (I := I x) (place x) (small x) (flags k x) (stages k x)
    constructor
    · have mapped := h.1
      cases hm : flags k x <;> cases hn : stages k x <;> simp [c,u,hm,hn] at mapped ⊢ <;> exact mapped
    · intro zero
      apply h.2
      have z := congrArg (algebraMap (K x) (L x)) zero
      cases hm : flags k x <;> cases hn : stages k x <;> simp [u,hm,hn] at z ⊢ <;> exact z
  have all := productPrefix_read ops place n A B
    (fun k hk x => cornerState_positive (lines x) (sectors x) (traceOne x) (flags k x))
    (fun k hk x => cornerState_positive (lines x) (sectors x) (traceOne x) (stages k x))
    initial readInitial alongInitial stage readStage alongStage support
    (fun k hk x => cornerState_positive (lines x) (sectors x) (traceOne x) (flags k x || stages k x))
    (fun k hk x => cornerState_idempotent (lines x) (sectors x) (traceOne x) (flags k x || stages k x))
    c u readU (fun k hk x => (coefficient k hk x).2) (fun k hk x => (coefficient k hk x).1)
    (fun k hk x => cornerFusion_gram (lines x) (sectors x) (traceOne x) (flags k x) (stages k x))
    (fun k hk x => by
      unfold A B
      rw [next k hk]
      exact (productRange_corner_state_normalized (sectors x) (traceOne x) (flags k x) (stages k x)).symm)
  exact all n le_rfl

end Holant.Oracle.Chart.RegisteredArithmetic
