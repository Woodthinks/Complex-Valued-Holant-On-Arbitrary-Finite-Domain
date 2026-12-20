import Holant.MachineRouteFrameSlot
import Holant.MachineFibreOrientedTrace

/-! A physical mask has the same trace test as a searched joint slot.
The characteristic bound controls every letter by embedding it into
the original alphabet. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Oracle.Transfer
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]

theorem frameRouteSlot_traceLaw (U : Matrix D (Word A) K) (V : Matrix (Word A) D K)
    (inverse : V * U = 1) (i : I) (unit : (Fintype.card (Rest A i) : K) ≠ 0)
    {p : ℕ} [CharP K p] (large : Fintype.card D < p) (e : Word A ↪ D) :
    (frameRouteSlot U V inverse i unit).TraceLaw := by
  let z : Word A := fun j => Classical.choice (inferInstance : Nonempty (A j))
  let fill : A i → Word A := fun a => Function.update z i a
  have injective : Function.Injective fill := by
    intro a b h
    simpa only [fill,Function.update_self] using congrFun h i
  have size := Fintype.card_le_of_injective (fun a => e (fill a)) (e.injective.comp injective)
  have dim : (Fintype.card (A i) : K) ≠ 0 := by
    intro zero
    exact (lt_of_le_of_lt size large).not_ge
      (Nat.le_of_dvd Fintype.card_pos ((CharP.cast_eq_zero_iff K p _).mp zero))
  let Q (j : I) := stack U V * canonicalSlot (A := A) j * stack V U
  have fit : Fits (U * V) Q canonicalSlot U V := ⟨rfl,inverse,fun _ => rfl⟩
  exact (fit.routeSlot_traceLaw i unit dim).of_matrices rfl rfl

end Holant.Oracle.Chart.JointFrame
