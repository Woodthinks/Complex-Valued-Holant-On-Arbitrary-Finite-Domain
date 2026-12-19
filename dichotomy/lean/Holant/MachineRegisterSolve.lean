import Holant.MachineRegisterPure
import Holant.MachineRegisterMarks

/-! Solving a full fibre, including its residual Pauli register and
all pure cycles. The projection tests are allowed in an algebraic
closure. Every query to the primal tables remains over the base field. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Oracle Tour ClassicalSum.Cycle Channel.Filtration.Rigid
attribute [local instance] portFinite portDecidable
variable {X Y : Type} {enc : X → Word} {code : Y → Word} {K : X → Type}
  [∀ x, Field (K x)] {e : Index K} {R : ∀ x, Fibre (K x)} {d w : ℕ}


structure Valid {K : Type} [Field K]
    (B : Fibre K) (d w : ℕ) (Ω : Type) [Field Ω] [Algebra K Ω] : Prop extends B.Bounded d w where
  active : ∀ i, ∃ z, Pieces.head (B.data i) z ≠ 0
  product : B.factors (algebraMap K Ω)
  tests : ∀ z, B.valid z → (B.load z).Certified d w Ω

namespace Access

variable {Ω : X → Type} [∀ x, Field (Ω x)] [∀ x, Algebra (K x) (Ω x)]
  [∀ x, Fintype (K x)] [∀ x, IsAlgClosed (Ω x)] {p : X → ℕ}
  [∀ x, Fact (p x).Prime] [∀ x, CharP (K x) (p x)]

theorem answer (h : Access enc e R) (cert : ∀ x, (R x).Valid d w (Ω x))
    (obs : Source.Observed enc e (fun x => (R x).reg))
    (ops : e.RingOps false (fun _ => True) enc) (hp : ∀ x, d < p x) :
    e.Item false (fun _ => True) enc (fun x => (R x).value) := by
  obtain ⟨z,a,hz⟩ := h.marks (fun x => (cert x).toBounded) ops (fun x => (cert x).active)
  have u := (h.load a).primal (fun x => (cert x).tests _ (hz x)) obs ops hp
  have v := ((h.pure a ops).pad ops (d := fun _ => d) (.const _ d)).walks.product ops
  exact (ops.mul u v).cong fun x =>
    (walk_result (cert x).product (hz x) (cert x).small).symm

end Access
end Holant.Quadratic.Mixed.WeylNetwork.Fibre
