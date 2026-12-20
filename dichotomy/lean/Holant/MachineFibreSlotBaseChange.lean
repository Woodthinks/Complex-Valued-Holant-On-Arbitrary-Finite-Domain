import Holant.MachineFibreOrientedTrace
import Holant.MachineTerminalSlotMap
import Holant.MachineRouteBridgeGauge
import Holant.ResidueTerminalPhysicalJointGauge

/-! The read slot already has a canonical trace law after extending
the coefficient field. No alignment between independent choices of
a right inverse is required. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Transfer
open scoped Classical

variable {D I K L : Type} [Fintype D] [Fintype I] [DecidableEq I] [Field K] [Field L]
    {d p : ℕ} [CharP K p] {s : Shape I d}
    {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
    {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}

theorem Fits.routeShapeSlot_base_trace (h : Fits P Q (shapeSlot s) U V) (φ : K →+* L)
    (i : I) (positive : 0 < (s i).val) (large : d < p) :
    ((h.routeShapeSlot i positive (shape_unit K large s i)).mapField φ).TraceLaw := by
  have map := h.map_field φ
  have eq : (fun j => (shapeSlot s j).map φ) = shapeSlot s :=
    funext fun j => shape_map φ s j
  rw [eq] at map
  have rest : (Fintype.card (Rest (ShapeLetter s) i) : L) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero φ).mpr (shape_unit K large s i)
  have dim : (Fintype.card (ShapeLetter s i) : K) ≠ 0 := by
    have bound := (s i).isLt
    have card : Fintype.card (ShapeLetter s i) = (s i).val := by
      simp only [ShapeLetter,Fintype.card_fin]
      omega
    rw [card]
    exact fun z => (show (s i).val < p by omega).not_ge
      (Nat.le_of_dvd positive ((CharP.cast_eq_zero_iff K p _).mp z))
  have dim' : (Fintype.card (ShapeLetter s i) : L) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero φ).mpr dim
  exact (map.routeShapeSlot_traceLaw i positive rest dim').of_matrices
    (routeShapeSlot_map_U φ h i positive _) (routeShapeSlot_map_V φ h i positive _)

theorem Fits.routeShapeSlot_directed_trace (h : Fits P Q (shapeSlot s) U V) (φ : K →+* L)
    (i : I) (positive : 0 < (s i).val) (large : d < p) (side : Bool) :
    (((h.routeShapeSlot i positive (shape_unit K large s i)).oriented side).mapField φ).TraceLaw := by
  have law := h.routeShapeSlot_base_trace φ i positive large
  cases side
  · exact law
  · exact law.transpose.of_matrices rfl rfl

end Holant.Oracle.Chart.JointFrame
