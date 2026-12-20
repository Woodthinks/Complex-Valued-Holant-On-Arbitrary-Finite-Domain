import Holant.ClassicalRoutePanelChecks
import Holant.ClassicalResidueRestriction

/-! All prefix trials use the same coefficient map. A witness over
the finite subfield lifts along its embedding before the constraints
are combined with the line and scalar relations. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route
open ClassicalSum ClassicalSum.Family Oracle.Routing
open scoped Classical
attribute [local instance] tupleSort Family.tupleEq

theorem trials_in_residue_field {O J Ω : Type} [CommRing O] [Field J] [Field Ω]
    {w : ℕ} (P : Panel w) (C : Family P.D) (base : P.row)
    (φ : O →+* ℂ) (ρ : O →+* Ω) (ι : J →+* Ω)
    (trials : ∀ t, Checks C (φ.comp (residueDomain ρ ι).subtype) (residueRestrict ρ ι)
      (sorts P) (P.batch.trial t) P.physical (fun y => P.aux y t)) :
    ∀ q, (C.integral φ).Realizes ρ (sorts P) (P.constraint base q).rel := by
  apply all P base
  intro t
  exact Checks.extend_coefficients (residueDomain ρ ι).subtype ι φ
    (residueRestrict ρ ι) ρ (fun z => (map_residueRestrict ρ ι z).symm) (trials t)

end Holant.Pauli.Route
