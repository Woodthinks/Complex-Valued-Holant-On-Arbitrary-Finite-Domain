import Holant.ScalarCoverTileOrder

/-! A physical port ordering reads both directions at once. Specialize
the Boolean orientation before instantiating the site and its row. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Change.Ready.Retained
open Channel.Filtration.Data.PhysicalLayout

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  {f : Config D → ℂ} {h : Ready f} {s : Finset I}
  {Z : Type} (P : Z ≃ h.LeftOut s) (first : Z → Bool)
  (E : Bool → Z → Type)
  (read : ∀ j b,D (h.tip (P j).val (turn (first j) b)) ≃ E b j)

def firstSpin (j : Z) : D (h.tip (P j).val (first j)) ≃ E false j := read j false

def lastSpin (j : Z) : D (h.tip (P j).val (!(first j))) ≃ E true j := read j true

end Holant.Pauli.Change.Ready.Retained
