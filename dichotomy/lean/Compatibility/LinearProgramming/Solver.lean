import Compatibility.LinearProgramming.Implementation
import CountingLP.Holant.Proofs.LinearProgramming.Support.CommonSupportProgram

/-! The actual common-support algorithm of CountingLib as a solver. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Compatibility
open LocalDrafts.RemoteWork.RationalLP.Support

def solver : Oracle.LP.Solver :=
  implement CommonSupportPoint.value CommonSupportProgram.Source.computes
    CommonSupportProgram.Source.response
    (fun d xs h => (CommonSupportProgram.Source.support d xs h).2.1)

end Holant.Compatibility

#print axioms Holant.Compatibility.solver
