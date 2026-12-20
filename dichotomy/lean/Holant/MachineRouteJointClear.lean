import Holant.MachineTransitionNativeFibreClear
import Holant.MachineRouteNativeJointModel

/-! The complete route test for a fibre is read from the same pure
cycle coefficients and reciprocal joint slot frames. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle Oracle.Tour ClassicalSum ClassicalSum.Cycle Oracle.Chart.Transfer
open scoped Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] {p d w : ℕ} [CharP L p]
  {B : Fibre K} {c : B.Valid d w Ω} {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} {b : ℕ} (names : F.A.register.Naming J d b)
  {X I H : Type} [Fintype H] {n t d' r : ℕ} [DecidableEq L]
  {D : Transfer.Local X I n t d' L} {G : Guide n t} {x : X}
  {M : End n → Matrix (Fin r) (Fin r) L}
  (embedding : Fin B.n ↪o Fin n)
  (actual : Transfer.NativeActual D G x (B.circle.pairing.extend embedding) M)
  (number : Fin d' ≃ H × H)

theorem clear_iff_joint_guide
    (cycles : ∀ q : Tour.Path n, q.Proper → G.Permits q →
      (∀ i,actual.pureAt q i) → Nonempty (actual.JointCycle number (RingHom.id L) q))
    (outside : ∀ s,s.1 ∉ Set.range embedding → ¬actual.activeAt s)
    (trace : let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
      ∀ j,Guide.trace N (B.circle.pairing.track j) ≠ 0 ↔
        Guide.trace M ((B.circle.pairing.track j).onWires embedding) ≠ 0) :
    Block.clear (some (F.block names)) ↔
      ∀ i,((D.batchRegrouped G (numberedRegroup number)).trial i).accepts x :=
  F.clear_iff_native_guide names embedding actual (numberedRegroup number)
    (actual.nativeTrace_of_joint_cycles number (RingHom.id L) cycles) outside trace

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
