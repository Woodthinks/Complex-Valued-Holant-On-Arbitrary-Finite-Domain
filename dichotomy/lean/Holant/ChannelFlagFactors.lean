import Holant.ChannelFlagSlots
import Holant.ChannelFlagPositiveProduct

/-!
# Positive returns factor inside every observed sector

The positive return itself is enough for the argument. No separate
availability of the occupied blocks or of their basis maps is needed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

variable {C U : Type} [Fintype C] [DecidableEq C] [Fintype U] [DecidableEq U]
  [Nonempty U] {G : Bundle C} {S : Set (Gate G U)} {P : Placement C U X}

theorem factors (L : Slot.Grid E) (H : Pauli.Physical S) (hd : D.PosDef) (hg : P.Allows S D)
    (h : Sectors E) (hw : ∀ i, (P.pair P).Allows S (L.gate {i})) (j : J) :
    ∃ (z : ℂ) (A : ∀ i, Op (L.T j i)), 0 < z ∧
      (L.V j)ᴴ * D * L.V j = z • Change.kron A ∧ ∀ i, (A i).PosDef := by
  have hi : Function.Injective (L.V j).mulVec := by
    intro u v he
    have he' := congrArg (fun w => (L.V j)ᴴ *ᵥ w) he
    simpa only [Matrix.mulVec_mulVec,L.iso,Matrix.one_mulVec] using he'
  let A := (L.V j)ᴴ * D * L.V j
  let t : Change.Config (L.T j) := fun i => Classical.choice (L.live j i)
  have ha : A.PosDef := hd.conjTranspose_mul_mul_same hi
  refine ⟨A t t,slotPart A t,ha.diag_pos,?_,slotPart_pos ha t⟩
  exact slot_product ha (fun i => sector_test L H hd hg h j {i} (hw i)) t

end Positive
end Holant.Channel.Filtration