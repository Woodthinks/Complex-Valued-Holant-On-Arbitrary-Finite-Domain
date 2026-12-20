import Holant.MachineRegisteredGuardedWeave
import Holant.ClassicalUniformCenterMixedCopy

/-! Numerically read the same controlled mixed copy on complete packet
branches and on scalar branches with only their physical identity line. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Oracle.Chart.RegisteredArithmetic
open Matrix Pauli Channel Descent Transfer UniformCenter Slot.Hilbert
open scoped Classical Kronecker ComplexOrder MatrixOrder

variable {D X : Type} [Fintype D] [DecidableEq D] {enc : X → Word}
  {K L : X → Type} [∀ x,Field (K x)] [∀ x,Field (L x)] [∀ x,Algebra (K x) (L x)]
  {e : Index K} (ops : e.RingOps false (fun _ => True) enc)
  (place : ∀ x,Place (L x))
  {A B I : X → Type} [∀ x,Fintype (A x)] [∀ x,DecidableEq (A x)] [∀ x,Nonempty (A x)]
  [∀ x,Fintype (B x)] [∀ x,DecidableEq (B x)] [∀ x,Nonempty (B x)]
  [∀ x,Fintype (I x)] [∀ x,DecidableEq (I x)] [∀ x,AddCommGroup (I x)]
  (U : ∀ x,Matrix D (A x × B x) ℂ) (isometry : ∀ x,(U x)ᴴ * U x = 1)
  (complete : X → Bool) (T : ∀ x,complete x = true → Projective (A x) (I x))
  (c : X → ℂ)
  (M : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x))
  (P : ∀ x,Matrix (D × D) (D × D) (K x))
  (readM : MatRead enc e M) (readP : MatRead enc e P)
  (alongM : ∀ x,Along (place x) (mixedCenter (U x) (c x) (complete x) (T x))
    ((algebraMap (K x) (L x)).mapMatrix (M x)))
  (alongP : ∀ x,Along (place x) (space (U x)) ((algebraMap (K x) (L x)).mapMatrix (P x)))
  (u : ∀ x,K x) (readScalar : e.Item false (fun _ => True) enc u) (live : ∀ x,u x ≠ 0)
  (scalar : ∀ x,Scalar (place x)
    (mixedWeaveWeight (A := A x) (B := B x) (I := I x) (c x) (complete x))
    (algebraMap (K x) (L x) (u x)))
  (specialized : ∀ x,LineIndex (complete x) (I x) → Matrix (D × D) (D × D) (L x))
  (alongLine : ∀ x i,Along (place x) (mixedLine (U x) (complete x) (T x) i) (specialized x i))

include ops isometry readM readP alongM alongP readScalar live scalar alongLine in
omit [(x : X) → DecidableEq (I x)] in
theorem mixed_copy_read :
    ∃ V : ∀ x,Matrix ((D × D) × (D × D)) ((D × D) × (D × D)) (K x),
      MatRead enc e V ∧ ∀ x,
        Along (place x) (Cut.copy (mixedLine (U x) (complete x) (T x)))
          ((algebraMap (K x) (L x)).mapMatrix (V x)) ∧
        ((algebraMap (K x) (L x)).mapMatrix (V x)) = Cut.copy (specialized x) := by
  exact guarded_weave_copy_read ops place
    (fun x => mixedCenter (U x) (c x) (complete x) (T x))
    (fun x => space (U x)) (fun x => (space_positive (U x)).isHermitian.eq)
    M P readM readP alongM alongP
    (fun x => mixedLine (U x) (complete x) (T x))
    (fun x => mixedWeaveWeight (A := A x) (B := B x) (I := I x) (c x) (complete x))
    u readScalar live scalar
    (fun x => guarded_mixed_center (U x) (isometry x) (c x) (complete x) (T x))
    (fun x i => mixedLine_rankOne (U x) (isometry x) (complete x) (T x) i)
    specialized alongLine

end Holant.Oracle.Chart.RegisteredArithmetic
