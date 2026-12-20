import Lean

/-! Apply Lean's auxiliary-lemma construction to a large, closed-over proof.
Terminal-coordinate proofs contain many occurrences of the same dependent
type. Collect local dependencies once on the expression DAG and share the
closed terms before passing the ordinary auxiliary theorem to the kernel. -/

set_option autoImplicit false
namespace Holant
open Lean Meta Elab Tactic

/-- A variant of as_aux_lemma for complete proofs in a parameter context.
Every proof term is built by the supplied tactics, then checked at its
original type by the kernel. The tactic only changes the representation
of the context and the amount of expression sharing. -/
elab "as_shared_lemma" " => " body:tacticSeq : tactic => withMainContext do
  let goal ← getMainGoal
  let goals ← Tactic.run goal (evalTactic body)
  unless goals.isEmpty do throwError "The auxiliary proof has unsolved goals"
  let value ← instantiateMVars (mkMVar goal)
  let type ← instantiateMVars (← goal.getType)
  if type.hasMVar || value.hasMVar then throwError "Unresolved metavariables in the proof"
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let mut vars := collectFVars (collectFVars {} type) value
  let mut xs := #[]
  for id in ctx.getFVarIds.reverse do
    if vars.fvarSet.contains id then
      let decl ← id.getDecl
      if decl.isLet (allowNondep := true) then
        throwError "Use as_shared_lemma before introducing local definitions"
      vars := collectFVars vars (← instantiateMVars decl.type)
      xs := xs.push (mkFVar id)
  xs := xs.reverse
  let t ← mkForallFVars xs type
  let v ← mkLambdaFVars xs value
  let terms := ShareCommon.shareCommon #[t, v]
  let us := (collectLevelParams (collectLevelParams {} terms[0]!) terms[1]!).params.toList
  let name ← mkAuxLemma us terms[0]! terms[1]!
  goal.assign (mkAppN (mkConst name (us.map mkLevelParam)) xs)

end Holant
