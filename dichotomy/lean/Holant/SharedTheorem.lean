import Lean

/-! An inferred theorem with explicit local binders. Closing over the required
variables once and sharing the resulting expressions avoids re-expanding large
dependent coordinate types during declaration elaboration. -/
set_option autoImplicit false

namespace Holant
open Lean Meta Elab

private def registerProof (n : Name) (body : Syntax) : TermElabM Unit := do
  let value ← withReducibleAndInstances <| Term.elabTermAndSynthesize body none
  let type ← instantiateMVars (← inferType value)
  if type.hasMVar || value.hasMVar || type.hasSorry || value.hasSorry then
    throwError "Expected a fully elaborated proof"
  unless ← isProp type do throwError "Expected a proof of a proposition"
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let mut vars := collectFVars (collectFVars {} type) value
  let mut xs := #[]
  for id in ctx.getFVarIds.reverse do
    if vars.fvarSet.contains id then
      let decl ← id.getDecl
      if decl.isLet (allowNondep := true) then
        throwError "Use shared_theorem under ordinary parameters"
      vars := collectFVars vars (← instantiateMVars decl.type)
      xs := xs.push (mkFVar id)
  xs := xs.reverse
  let t ← instantiateMVars (← mkForallFVars xs type)
  let v ← instantiateMVars (← mkLambdaFVars xs value)
  if t.hasMVar || v.hasMVar || t.hasFVar || v.hasFVar then
    throwError "The theorem was not fully closed"
  let terms := ShareCommon.shareCommon #[t, v]
  let us := (collectLevelParams (collectLevelParams {} terms[0]!) terms[1]!).params.toList
  -- Name the closed proposition once. Computing the premise-selection
  -- index can otherwise visit repeated coordinate types exponentially many
  -- times. The theorem and every use are checked with the same kernel.
  let statement ← mkAuxDeclName `_statement
  addDecl (.defnDecl {
    name := statement
    levelParams := us
    type := mkSort .zero
    value := terms[0]!
    hints := .abbrev
    safety := .safe
  })
  setReducibleAttribute statement
  addDecl (.thmDecl {
    name := n
    levelParams := us
    type := mkConst statement (us.map mkLevelParam)
    value := terms[1]!
  })

/-- Infer the statement of an ordinary kernel-checked theorem from its proof. -/
elab "shared_theorem " id:ident bs:bracketedBinder* " := " body:term : command => do
  let n := (← getCurrNamespace) ++ id.getId
  Command.runTermElabM fun _ => Term.elabBinders (bs.map (·.raw)) fun _ => do
    Term.withDeclName n <| registerProof n body

end Holant
