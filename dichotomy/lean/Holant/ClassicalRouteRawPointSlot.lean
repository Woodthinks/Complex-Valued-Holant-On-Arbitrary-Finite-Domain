import Holant.ClassicalRoutePointSlot
import Holant.ClassicalRouteSlotRescale

/-! The physical slot may use its unnormalized matrix-unit embedding;
its reciprocal uses only the spectator cardinality. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Oracle.Transfer Oracle.Chart.Transfer Slot.Toral Slot.Hilbert
open scoped Classical MatrixOrder ComplexOrder

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}

abbrev pointRest (x : W.Point) := Slot.rest ((W.item x.1).L.T x.2.1) x.2.2

abbrev pointRaw (x : W.Point) := raw ((W.item x.1).L.position x.2.2 x.2.1)

abbrev pointFactor (x : W.Point) := factor (W.pointRest x)

omit [DecidableEq D] in
theorem pointFactor_ne (x : W.Point) : W.pointFactor x ≠ 0 :=
  (Slot.Hilbert.pos (B := W.pointRest x)).ne'

omit [DecidableEq D] in
theorem pointFactor_square (x : W.Point) :
    W.pointFactor x * W.pointFactor x = (Fintype.card (W.pointRest x) : ℂ)⁻¹ := by
  have nonzero : (Fintype.card (W.pointRest x) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  apply mul_right_cancel₀ nonzero
  rw [inv_mul_cancel₀ nonzero]
  exact Slot.Hilbert.unit (B := W.pointRest x)

def rawPointSlot (x : W.Point) : SlotLift (W.pointSpace x) (SpaceAt x) :=
  (W.pointSlot x).rescale (W.pointFactor x)⁻¹ (inv_ne_zero (W.pointFactor_ne x))

omit [DecidableEq D] in
theorem rawPointSlot_U (x : W.Point) : (W.rawPointSlot x).U = W.pointRaw x := by
  change (W.pointFactor x)⁻¹ • W.pointLift x = _
  rw [pointLift,lift,smul_smul,inv_mul_cancel₀ (W.pointFactor_ne x),one_smul]

omit [DecidableEq D] in
theorem rawPointSlot_V (x : W.Point) :
    (W.rawPointSlot x).V = (Fintype.card (W.pointRest x) : ℂ)⁻¹ • (W.pointRaw x)ᴴ := by
  change ((W.pointFactor x)⁻¹)⁻¹ • (W.pointLift x)ᴴ = _
  rw [inv_inv,pointLift,lift,Matrix.conjTranspose_smul,Slot.Hilbert.real,
    smul_smul,W.pointFactor_square]

omit [DecidableEq D] in
/-- Changing to raw slot coordinates leaves the entire pure physical
transition unchanged. -/
theorem point_transition_raw {x y : W.Point}
    (M : Matrix (SpaceAt x) (SpaceAt y) ℂ)
    (N : Matrix (SpaceAt y) (SpaceAt x) ℂ) :
    ClassicalSum.Cycle.Transition.C
      ((W.pointSlot x).bridge (W.pointSlot y) M N)
      ((W.pointSlot y).bridge (W.pointSlot x) N M) =
    ClassicalSum.Cycle.Transition.C
      ((W.rawPointSlot x).bridge (W.rawPointSlot y) M N)
      ((W.rawPointSlot y).bridge (W.rawPointSlot x) N M) := by
  exact (Oracle.Transfer.SlotLift.transition_rescale (W.pointSlot x) (W.pointSlot y)
    (W.pointFactor x)⁻¹ (W.pointFactor y)⁻¹
    (inv_ne_zero (W.pointFactor_ne x)) (inv_ne_zero (W.pointFactor_ne y)) M N).symm

end Holant.Pauli.Sites.Selection
