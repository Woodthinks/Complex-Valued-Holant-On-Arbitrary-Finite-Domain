import Holant.MachineTransitionFibreClear
import Holant.MachineRouteRegroupedSupport
import Holant.MachineRouteNativeActualData

/-! Regrouped numerical route tests detect precisely the nonvanishing
unregistered cycle factors of a placed fibre. -/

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

theorem clear_iff_regrouped_guide (e : Fin B.n ↪o Fin n)
    (R : Transfer.Actual D G x (B.circle.pairing.extend e) M) (π : Equiv.Perm (Fin d' × Fin d'))
    (native : R.NativeTrace π) (outside : ∀ s, s.1 ∉ Set.range e → ¬ R.activeAt s)
    (trace : let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
      ∀ j, Guide.trace N (B.circle.pairing.track j) ≠ 0 ↔
        Guide.trace M ((B.circle.pairing.track j).onWires e) ≠ 0) :
    Block.clear (some (F.block names)) ↔ ∀ i, ((D.batchRegrouped G π).trial i).accepts x :=
  (F.clear_iff_pure_walks names).trans
    ((Pairing.walks_live_of_embedding e (B.circle.pairing.extend_advance e)
      (fun s h => R.inactive s (outside s h)) trace).trans (R.support_regrouped π native))

/-- The physical transfer width and the spin width of the actual
coefficient reads are independent. The pure-walk comparison uses the
spin width throughout. -/
theorem clear_iff_native_guide {r : ℕ} {M' : End n → Matrix (Fin r) (Fin r) L}
    (e : Fin B.n ↪o Fin n) (R : Transfer.NativeActual D G x (B.circle.pairing.extend e) M')
    (π : Equiv.Perm (Fin d' × Fin d')) (native : R.NativeTrace π)
    (outside : ∀ s, s.1 ∉ Set.range e → ¬ R.activeAt s)
    (trace : let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
      ∀ j, Guide.trace N (B.circle.pairing.track j) ≠ 0 ↔
        Guide.trace M' ((B.circle.pairing.track j).onWires e) ≠ 0) :
    Block.clear (some (F.block names)) ↔ ∀ i, ((D.batchRegrouped G π).trial i).accepts x :=
  (F.clear_iff_pure_walks names).trans
    ((Pairing.walks_live_of_embedding e (B.circle.pairing.extend_advance e)
      (fun s h => R.inactive s (outside s h)) trace).trans (R.support π native))

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
