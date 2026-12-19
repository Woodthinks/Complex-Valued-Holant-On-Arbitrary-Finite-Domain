import Holant.MachineRoutePoweredTrace
import Holant.ClassicalResidueRestriction

/-! A scalar from the regrouped physical moment lifts through paired
spin gauges over the residue extension. If the transfer is computed
over a smaller field, only its moment needs to restrict to that field. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Route

open Matrix ClassicalSum.Family ClassicalSum.Cycle Oracle.Chart.Transfer
open scoped Classical

variable {X O K L : Type} [Fintype X] [DecidableEq X] [CommRing O] [Field K] [Field L]
  {φ : O →+* ℂ} {ρ : O →+* L} {j : K →+* L}
  {a : Coordinates X ℂ} {b : Coordinates X L} {M : Map (X × X) (X × X)} {T : MapOn (X × X) K}

theorem native_moment_restrict (h : ∃ A : MapOn (X × X) O,
    A.map φ = a.matrixLift.reframe a.matrixLift M ∧
      A.map ρ = b.matrixLift.reframe b.matrixLift (T.map j)) (m : ℕ) :
    ∃ z : residueDomain ρ j, (φ.comp (residueDomain ρ j).subtype) z = gate m (regroupMap M) ∧
      residueRestrict ρ j z = gate m (regroupMap T) := by
  obtain ⟨A,hφ,hρ⟩ := h
  have reads : ρ (moment m (regroupMap A)) = j (gate m (regroupMap T)) := by
    rw [native_moment_map,hρ,regroup_gate_reframe]
    exact (moment_map j m (regroupMap T)).symm
  refine ⟨⟨moment m (regroupMap A),⟨_,reads.symm⟩⟩,?_,?_⟩
  · change φ (moment m (regroupMap A)) = _
    rw [native_moment_map,hφ,regroup_gate_reframe]
  · apply j.injective
    rw [map_residueRestrict]
    exact reads

end Holant.Pauli.Route
