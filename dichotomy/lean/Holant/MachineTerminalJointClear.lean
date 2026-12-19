import Holant.MachineTransitionNativeFibreClear
import Holant.MachineRouteNativeJointModel
import Holant.MachineTerminalJointAlignment

/-! Use the cycle products on joint terminal slots to certify the pure
test on the very same block that carries the registered naming. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed

open Matrix Oracle Oracle.Tour ClassicalSum ClassicalSum.Cycle
open scoped Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] {p d w : ℕ} [CharP L p]
  {B : Fibre K} {c : B.Valid d w Ω} {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} {b : ℕ} (names : F.A.register.Naming J d b)
  {X I : Type} {n t d' : ℕ} [DecidableEq L]
  {D : Transfer.Local X I n t d' L} {G : Guide n t} {x : X}
  {M : End n → Matrix (Fin d') (Fin d') L}

open Oracle.Chart.Transfer Pauli.Route

theorem clear_iff_joint_cycles {r : ℕ} {M' : End n → Matrix (Fin r) (Fin r) L}
    {A : Type} [Fintype A]
    (e : Fin B.n ↪o Fin n) (R : Oracle.Transfer.NativeActual D G x (B.circle.pairing.extend e) M')
    (num : Fin d' ≃ A × A)
    (cycles : ∀ q : Oracle.Tour.Path n, q.Proper → G.Permits q →
      (∀ i,R.pureAt q i) → Nonempty (R.JointCycle num θ.toRingHom q))
    (outside : ∀ s, s.1 ∉ Set.range e → ¬ R.activeAt s)
    (trace : let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
      ∀ j, Guide.trace N (B.circle.pairing.track j) ≠ 0 ↔
        Guide.trace M' ((B.circle.pairing.track j).onWires e) ≠ 0) :
    Block.clear (some (F.block names)) ↔
      ∀ i, ((D.batchRegrouped G (numberedRegroup num)).trial i).accepts x :=
  F.clear_iff_native_guide names e R _ (R.nativeTrace_of_joint_cycles num θ.toRingHom cycles) outside trace

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
