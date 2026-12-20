import Holant.ProofSharing

/-! Exact application for a fully specified proof in dependent coordinates.
Inference of the witness and conversion to the goal are separate operations.
In particular the elaborator need not search for any matrix or field data
by unfolding the surrounding terminal construction. -/

set_option autoImplicit false
namespace Holant
open Lean Meta Elab Tactic

/-- Close a goal with a complete proof whose inferred type is definitionally
equal to the target. Both checks use Lean's kernel in the current context.
The enclosing theorem is checked again when it is declared. -/
elab "kernel_exact " tm:term : tactic => withMainContext do
  let goal ← getMainGoal
  let value ← instantiateMVars (← Term.elabTermAndSynthesize tm none)
  let target ← instantiateMVars (← goal.getType)
  if value.hasMVar || target.hasMVar || value.hasSorry then
    throwError "Expected a fully elaborated proof and target"
  let env ← getEnv
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let .ok type := Kernel.check env ctx value
    | throwError "Kernel rejected the proposed term"
  let .ok true := Kernel.isDefEq env ctx type target
    | throwError "Kernel could not identify the inferred type with the goal"
  goal.assign value
  replaceMainGoal []

end Holant
