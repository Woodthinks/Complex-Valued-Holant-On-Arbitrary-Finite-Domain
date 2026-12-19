import Holant.MachineCycleEmbedding
import Holant.MachineTransitionDetect
import Holant.MachineRegisterPlaced

/-! The guide's support test checks the same cycles as a separated
fibre. Formal wires outside the fibre are harmless fixed points, and
the common coefficient extension preserves trace nonvanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed

open Matrix Oracle Oracle.Tour ClassicalSum ClassicalSum.Cycle
open scoped Classical

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] {p d w : ℕ} [CharP L p]
  {B : Fibre K} {c : B.Valid d w Ω} {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)
  {J : Type} {b : ℕ} (names : F.A.register.Naming J d b)

theorem clear_iff_pure_walks : Block.clear (some (F.block names)) ↔
    ∀ z ∈ B.circle.walks (B.matrices F.z) d, z.value ≠ 0 := by
  change (∀ z ∈ F.ws, z.value ≠ 0) ↔ _
  rw [← Walk.product_live, ← Walk.product_live]
  have eq : Walk.product F.ws = algebraMap K L (Walk.product (B.circle.walks (B.matrices F.z) d)) := by
    rw [Walk.product_correct, ws, Walk.change_all]
  rw [eq, map_ne_zero_iff _ (algebraMap K L).injective]

variable {X I : Type} {n t d' : ℕ} [DecidableEq L]
  {D : Transfer.Local X I n t d' L} {G : Guide n t} {x : X}
  {M : End n → Matrix (Fin d') (Fin d') L}

theorem clear_iff_guide {P : Pairing n} (e : Fin B.n ↪o Fin n)
    (R : Transfer.Actual D G x P M)
    (move : ∀ s, P.advance (End.onWires e s) = End.onWires e (B.circle.pairing.advance s))
    (outside : ∀ s, s.1 ∉ Set.range e → ¬ R.activeAt s)
    (trace : let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
      ∀ j, Guide.trace N (B.circle.pairing.track j) ≠ 0 ↔
        Guide.trace M ((B.circle.pairing.track j).onWires e) ≠ 0) :
    Block.clear (some (F.block names)) ↔ ∀ i, ((D.batch G).trial i).accepts x :=
  (F.clear_iff_pure_walks names).trans
    ((Pairing.walks_live_of_embedding e move (fun s h => R.inactive s (outside s h)) trace).trans R.support)

theorem clear_iff_extended_guide (e : Fin B.n ↪o Fin n)
    (R : Transfer.Actual D G x (B.circle.pairing.extend e) M)
    (outside : ∀ s, s.1 ∉ Set.range e → ¬ R.activeAt s)
    (trace : let N := B.circle.pairing.pad B.w (B.circle.arc (B.matrices F.z)) d
      ∀ j, Guide.trace N (B.circle.pairing.track j) ≠ 0 ↔
        Guide.trace M ((B.circle.pairing.track j).onWires e) ≠ 0) :
    Block.clear (some (F.block names)) ↔ ∀ i, ((D.batch G).trial i).accepts x :=
  F.clear_iff_guide names e R (B.circle.pairing.extend_advance e) outside trace

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
