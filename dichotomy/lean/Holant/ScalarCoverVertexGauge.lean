import Holant.MachineRegisteredExpectation
import Holant.ScalarCoverVertexTest
import Holant.MachineTerminalFibreValidity

/-! The anchor of the measured register and the native register row
are conjugate up to a scalar. This preserves the entire eigenvalue. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Matrix Oracle.Chart Oracle.Chart.Weyl Descent
open scoped Classical
attribute [local instance] portFinite portDecidable portGroup

variable {K L Ω E : Type} [Field K] [Field L] [Field Ω] [Field E] [Algebra K L] [Algebra K Ω]
  {p d w : ℕ} [CharP L p] {B : Fibre K} {c : B.Valid d w Ω}
  {θ : L →ₐ[K] Ω} {hp : d < p} (F : Placed c θ hp)

theorem vertex_eigenvalue (v : Fin B.reg.v) (T : TerminalComparison B Ω v)
    (P N : ∀ j,Matrix (Port B.reg.p B.reg.D v j) (Port B.reg.p B.reg.D v j) Ω)
    (gauge : ∀ i,N i = T.slot i * P i * T.unslot i)
    (r : Ω) :
    kron P *ᵥ T.registered = r • T.registered ↔
      kron N *ᵥ (θ.toRingHom ∘ F.A.register.f v) = r • (θ.toRingHom ∘ F.A.register.f v) := by
  obtain ⟨a,nz,h⟩ := T.retained_slice (F.z v) (F.hz v)
  have move : θ.toRingHom ∘ F.A.register.f v = a • (kron T.slot *ᵥ T.registered) := by
    refine Eq.trans ?_ h
    exact funext fun _ => θ.commutes _
  have inverse : kron T.unslot * kron T.slot = 1 := by
    rw [kron_mul,funext T.unslot_inv,kron_one]
  refine Follows.eigen_change _ _ inverse nz move ?_ r
  rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,kron_mul,kron_mul]
  have eq : (fun i => N i * T.slot i) = fun i => T.slot i * P i := by
    funext i
    rw [gauge,Matrix.mul_assoc,T.unslot_inv,Matrix.mul_one]
  rw [eq]

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
