import Holant.MachineRegisteredRankRead
import Holant.MachineRegisteredSupportRead
import Holant.ClassicalUniformCenterGuardSupport
import Holant.ChannelFlagPower

/-! A readable positive marginal with regular Gram spectrum yields its
exact support and bounded rank in the same numerical field. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Channel Pauli Descent Oracle.Chart.Transfer Channel.Filtration Channel.Filtration.ReplayOp
open scoped Classical MatrixOrder ComplexOrder

variable {X A : Type} [Fintype A] [DecidableEq A] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x))
  (physical : X → Channel.Op A) (positive : ∀ x,(physical x).PosSemidef)
  (numerical : ∀ x,Matrix A A (K x)) (read : MatRead enc e numerical)
  (along : ∀ x,Along (place x) (physical x)
    ((algebraMap (K x) (L x)).mapMatrix (numerical x)))
  (regular : ∀ x,Replay.regular (Good (place x)) (physical x * (physical x)ᴴ))

include ops read along regular in
theorem positive_support_read :
    ∃ support : ∀ x,Matrix A A (K x),MatRead enc e support ∧
      ∀ x,Along (place x) (powerAt (positive x) 0)
        ((algebraMap (K x) (L x)).mapMatrix (support x)) := by
  let F := numerical
  let G := fun x => (numerical x)ᵀ
  let C := physical
  let T := fun x => (physical x)ᵀ
  let P := fun x => powerAt (positive x) 0
  have readG : MatRead enc e G := fun a b => read b a
  have alongG (x : X) : Along (place x) (T x)
      ((algebraMap (K x) (L x)).mapMatrix (G x)) := by
    exact (along x).transpose
  have adjF (x : X) : ∃ N,Along (place x) (C x)ᴴ N := by
    exact ⟨_,(positive x).isHermitian.eq.symm ▸ along x⟩
  have adjG (x : X) : ∃ N,Along (place x) (T x)ᴴ N := by
    have hermitian : (T x)ᴴ = T x := (positive x).transpose.isHermitian.eq
    exact ⟨_,hermitian.symm ▸ alongG x⟩
  have regularG (x : X) : Replay.regular (Good (place x)) (T x * (T x)ᴴ) := by
    have eq : T x * (T x)ᴴ = (C x * (C x)ᴴ)ᵀ := by
      rw [(positive x).isHermitian.eq,(positive x).transpose.isHermitian.eq,
        Matrix.transpose_mul]
    rw [eq]
    simpa only [Replay.regular,Matrix.spectrum_transpose] using regular x
  have supportF (x : X) : SupportOf (C x * (C x)ᴴ) (P x) := by
    rw [(positive x).isHermitian.eq]
    have hp : (C x * C x).PosSemidef := by
      simpa only [C,(positive x).isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose (C x)
    have support := powerAt_support hp
    rw [powerAt_zero_square (positive x) hp] at support
    exact support
  have supportG (x : X) : SupportOf (T x * (T x)ᴴ) (P x)ᵀ := by
    rw [(positive x).transpose.isHermitian.eq]
    have hp : (T x * T x).PosSemidef := by
      simpa only [T,(positive x).transpose.isHermitian.eq] using Matrix.posSemidef_self_mul_conjTranspose (T x)
    have support := powerAt_support hp
    rw [powerAt_zero_square (positive x).transpose hp,
      Channel.Filtration.Positive.power_transpose] at support
    exact support
  exact Images.paired_support_read ops place F G read readG C T P along adjF alongG adjG
    regular regularG supportF supportG

include ops positive read along regular in
theorem positive_rank_count_read {p : X → ℕ} [∀ x,CharP (L x) (p x)]
    (large : ∀ x,Fintype.card A < p x) : Counts enc (fun x => (physical x).rank) := by
  obtain ⟨support,readSupport,alongSupport⟩ :=
    positive_support_read ops place physical positive numerical read along regular
  exact marginal_rank_count_read ops place support large physical positive alongSupport readSupport

end Holant.Oracle.Chart.RegisteredArithmetic
