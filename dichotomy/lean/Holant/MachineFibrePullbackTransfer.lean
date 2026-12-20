import Holant.MachineRouteBridgeGauge
import Holant.MachineRouteSpinSupport

/-! Both endpoint changes cancel in the conjugation transfer, including
the nonzero scalar used when the invertible column was selected. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Transfer ClassicalSum.Cycle.Transition
open scoped Classical

variable {X A K L : Type} [Field K] [Field L] [Fintype X] [Fintype A] [DecidableEq A]

theorem pullback_transfer (φ : K →+* L) {P Q : Matrix X X K}
    (s : SlotLift P A) (t : SlotLift Q A)
    (a : SlotLift (P.map φ) A) (b : SlotLift (Q.map φ) A)
    (F Fback G Gback : Matrix A A L)
    (fleft : Fback * F = 1) (fright : F * Fback = 1)
    (gleft : Gback * G = 1) (gright : G * Gback = 1)
    (position : (s.mapField φ).U = a.U * between Fback F ∧
      (s.mapField φ).V = between F Fback * a.V ∧
      (t.mapField φ).U = b.U * between Gback G ∧
      (t.mapField φ).V = between G Gback * b.V)
    (M N : Matrix A A L) (R Rback : Matrix A A K)
    (c : L) (hc : c ≠ 0)
    (baseInverse : N * M = 1) (pair : R.map φ = c • (F * M * Gback))
    (inverse : R.map φ * Rback.map φ = 1) :
    (C (s.bridge t R Rback) (t.bridge s Rback R)).map φ =
      C (a.bridge b M N) (b.bridge a N M) := by
  have cancel := a.projective_gauge_bridge_pair_explicit b F Fback G Gback
    fleft fright gleft gright M N (R.map φ) (Rback.map φ) c hc baseInverse pair inverse
  obtain ⟨su,sv,tu,tv⟩ := position
  rw [conjugation_map,map_slot_bridge,map_slot_bridge]
  change s.U.map φ = _ at su
  change s.V.map φ = _ at sv
  change t.U.map φ = _ at tu
  change t.V.map φ = _ at tv
  rw [su,sv,tu,tv]
  exact congrArg₂ C cancel.1 cancel.2

end Holant.Oracle.Transfer.SlotLift
