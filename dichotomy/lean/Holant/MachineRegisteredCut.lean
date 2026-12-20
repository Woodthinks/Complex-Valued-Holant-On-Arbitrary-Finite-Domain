import Holant.MachineRegisterPlaced
import Holant.MachineCutFrobenius

/-! The projectors read by a placed register retain the physical packet
cut after passing to the chosen extension field. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
open Oracle.Chart

variable {K L Ω : Type} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra K Ω] {p d w : ℕ} [CharP L p]
  {B : Fibre K} {c : B.Valid d w Ω} {θ : L →ₐ[K] Ω} {hp : d < p}
  (P : Placed c θ hp)

theorem packet_cut (i : Fin P.A.n) : Cut (P.A.Q i) := by
  let _ : Fintype (B.reg.D i) := B.reg.df i
  let _ : DecidableEq (B.reg.D i) := B.reg.de i
  exact Cut.mapped (X := B.reg.D i × B.reg.D i) (P := P.src.Q i)
    (algebraMap K L) (P.valid.cut i)

end Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed
