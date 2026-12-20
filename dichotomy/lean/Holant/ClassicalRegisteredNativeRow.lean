import Holant.ClassicalRegisteredNativeSlot
import Holant.ClassicalRouteGaugedReturn
import Holant.ClassicalRouteGaugeBridge
import Holant.ClassicalRouteRawPointSlot

/-! A row can be read in any outer spin coordinates and any basis of
the selected factor. Only the resulting whole transfer is specialized. -/
set_option autoImplicit false
set_option maxHeartbeats 540000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Oracle.Chart.Transfer Oracle.Transfer Slot.Hilbert Slot.Toral
open scoped Classical ComplexOrder

variable {α D V : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle α} {S : Set (Gate G D)} [Fintype V]
  {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ u, Change.Config (Local I (fun _ => D) u) → ℂ}
  {x : W.Point} (g : Route.Coordinates D ℂ) (F Fback : Op (SpaceAt x))
  (left : Fback * F = 1) (right : F * Fback = 1)

abbrev returnSlot (x : W.Point) (g : Route.Coordinates D ℂ) (F Fback : Op (SpaceAt x))
    (left : Fback * F = 1) (right : F * Fback = 1) :=
  (Along.SlotCoordinates.reframe (W.rawPointSlot x) g.matrixLift).gauge F Fback left right

private theorem transformed_bridge (s : SlotLift (W.pointSpace x) (SpaceAt x))
    (A B : Op (SpaceAt x)) :
    g.matrixLift.U * s.bridge s A B * g.matrixLift.V =
      (Along.SlotCoordinates.reframe s g.matrixLift).bridge
        (Along.SlotCoordinates.reframe s g.matrixLift) A B := by
  simp only [SlotLift.bridge,Along.SlotCoordinates.reframe,Matrix.mul_assoc]

theorem ActualRow.native_form (hf : W.Flat f) {T : MapOn (D × D) ℂ}
    (row : W.ActualRow f x x T) :
    let t := returnSlot x g F Fback left right
    let R := g.matrixLift.reframe g.matrixLift T
    let P := g.matrixLift.U * W.pointSpace x * g.matrixLift.V
    (∃ A B : Op (SpaceAt x),A * B = 1 ∧ B * A = 1 ∧
      R = C (t.bridge t A B) (t.bridge t B A)) ∨ R = Z P P := by
  rcases row with ⟨M,travel,rfl⟩|rfl
  · have prop := travel.proportional hf
    let A := (normFactor M)⁻¹ • M
    let B := Mᴴ
    have ab : A * B = 1 := by
      unfold A B
      rw [Matrix.smul_mul,prop.factor.2.1,smul_smul,inv_mul_cancel₀ prop.factor.1.ne',one_smul]
    have ba : B * A = 1 := by
      unfold A B
      rw [Matrix.mul_smul,prop.factor.2.2,smul_smul,inv_mul_cancel₀ prop.factor.1.ne',one_smul]
    have turn (Y Z₀ : Op (SpaceAt x)) (inv : Y * Z₀ = 1) :
        (F * Y * Fback) * (F * Z₀ * Fback) = 1 := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Fback F,left,Matrix.one_mul,← Matrix.mul_assoc Y Z₀,
        inv,Matrix.one_mul,right]
    refine Or.inl ⟨F * A * Fback,F * B * Fback,turn _ _ ab,turn _ _ ba,?_⟩
    dsimp only [returnSlot,liftMap]
    rw [embedded_adjoint_as_pointSlot_bridge M prop,embedded_as_pointSlot_bridge,
      point_transition_raw,Route.Coordinates.reframe_conjugation,← Matrix.mul_assoc,
      transformed_bridge,transformed_bridge,SlotLift.gauge_bridge,SlotLift.gauge_bridge]
  · exact Or.inr (g.matrixLift.reframe_reset g.matrixLift _ _)

end Holant.Pauli.Sites.Selection
