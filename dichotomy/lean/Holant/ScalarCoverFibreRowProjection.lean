import Holant.ScalarCoverFibreMap
import Holant.ScalarCoverFibreCoordinateReads

/-! Read the solver row using the product on its actual pair set. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
noncomputable section
namespace Holant.Pauli.Sites.Selection.Plan.Viewed

/-- Unfolding exposes the register argument and the product over the local pair set. -/
abbrev fibreLocalData_projection := @fibreLocalData.eq_1

end Holant.Pauli.Sites.Selection.Plan.Viewed
