import Lean

/-! Kernel-checked sharing of proofs whose conclusion is inferred from a slot calculation. -/
set_option autoImplicit false

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open Lean Meta Elab

/-- Elaborate an ordinary proof, then close it over the parameters it uses and
share the repeated coordinate expressions in its inferred type and value. -/
elab "as_shared_proof% " body:term : term <= expectedType? => do
  let value ← withReducibleAndInstances <| Term.elabTermAndSynthesize body expectedType?
  let type ← instantiateMVars (← inferType value)
  if type.hasMVar || value.hasMVar || type.hasSorry || value.hasSorry then
    throwError "The slot proof must be fully elaborated"
  unless ← isProp type do throwError "Expected a proof of a proposition"
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let mut vars := collectFVars (collectFVars {} type) value
  let mut xs := #[]
  for id in ctx.getFVarIds.reverse do
    if vars.fvarSet.contains id then
      let decl ← id.getDecl
      if decl.isLet (allowNondep := true) then
        throwError "Use as_shared_proof% under ordinary parameters"
      vars := collectFVars vars (← instantiateMVars decl.type)
      xs := xs.push (mkFVar id)
  xs := xs.reverse
  let t ← instantiateMVars (← mkForallFVars xs type)
  let v ← instantiateMVars (← mkLambdaFVars xs value)
  if t.hasMVar || v.hasMVar || t.hasFVar || v.hasFVar then
    throwError "The slot proof's context was not fully closed"
  let terms := ShareCommon.shareCommon #[t, v]
  let us := (collectLevelParams (collectLevelParams {} terms[0]!) terms[1]!).params.toList
  let name ← mkAuxLemma us terms[0]! terms[1]!
  return mkAppN (mkConst name (us.map mkLevelParam)) xs

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
