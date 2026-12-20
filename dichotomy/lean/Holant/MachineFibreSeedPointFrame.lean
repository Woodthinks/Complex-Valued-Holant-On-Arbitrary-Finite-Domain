import Holant.MachineFibreSeedFrame
import Holant.MachineFibreLineFrame
import Holant.ClassicalRouteRawPointSlot

/-! The choice of scalar normalizing a physical point cancels from its projector. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Oracle.Transfer Oracle.Chart.Transfer Slot.Toral
open scoped Classical ComplexOrder MatrixOrder

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}


open Pauli.Route
variable {K J : Type} [Field K] [Field J] {ν : Descent.Place K} {φ : J →+* K}

theorem lineFrame_raw_slot (x : W.Point) {P : Matrix (D × D) (D × D) K}
    (s : SlotLift P (SpaceAt x)) (g : SpinFrame D K) (F : Matrix (SpaceAt x) (SpaceAt x) ℂ)
    (left : Fᴴ * F = 1)
    (read : ∃ r : ℂ,∃ hr : r ≠ 0,SlotLift.ReadsFrame ν ((W.rawPointSlot x).rescale r hr)
      s g.1.matrixLift g.2.matrixLift F Fᴴ)
    (Q : Matrix (SpaceAt x × SpaceAt x) (SpaceAt x × SpaceAt x) ℂ)
    (M : Matrix (D × D) (D × D) J) :
    LineFrame ν φ g (W.pointLift x * Q * (W.pointLift x)ᴴ) M ↔
      ∃ R,Along ν (between F Fᴴ * Q * between Fᴴ F) R ∧ s.U * R * s.V = M.map φ := by
  obtain ⟨r,hr,h⟩ := read
  have actual := h.line left Q (M.map φ)
  rw [SlotLift.rescale_line,rawPointSlot,SlotLift.rescale_line] at actual
  exact actual

end Holant.Pauli.Sites.Selection
