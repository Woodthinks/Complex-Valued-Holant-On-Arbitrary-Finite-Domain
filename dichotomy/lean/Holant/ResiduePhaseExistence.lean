import Holant.ResiduePhaseDirections
import Holant.ResiduePhaseIdempotent

set_option autoImplicit false
noncomputable section

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration
open Channel.Filtration.ReplayOp
open scoped Classical
variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {E : Set ℂ} {y : Physical.Input k D I} (n : NormalModel pin b M L E y)

theorem angular_exists : ∃ u,n.Angular u := by
  let _ : CharP k n.p := n.characteristic
  exact n.has_angular_shift_of_separator (n.place.phase_separator n.prime.pos)

end Holant.Many.Restart.EmpiricalScan.NormalModel
