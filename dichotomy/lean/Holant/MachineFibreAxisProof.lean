import Holant.MachineFibreAxisConstructor
import Lean

/-! Use the vertex and mask data from the trace at their inferred types.
The incidence vertex is definitionally the vertex expected by the constructor.
The key equation supplies all three implicit key coordinates. -/

set_option autoImplicit false

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open Lean Meta Elab

private def axisArg (stx : Syntax) : TermElabM Expr := do
  let val ← Term.elabTermAndSynthesize stx none
  if val.hasMVar || val.hasSorry then throwErrorAt stx "Expected a complete argument"
  return val

private def axisProd (e : Expr) : TermElabM (Expr × Expr) := do
  let prod ← whnf e
  unless prod.isAppOfArity ``Prod.mk 4 do throwError "Expected a pair in the key"
  return (prod.getAppArgs[2]!, prod.getAppArgs[3]!)

/-- Apply the coordinate theorem with the slots and tag of the given key formula.
Lean checks the complete application when declaring the theorem. -/
elab "axis_coordinates% " ctor:term:max "[" coords:term,* "]" formula:term:max
    "[" proofs:term,* "]" : term => do
  let fn ← axisArg ctor
  unless fn.getAppFn.isConstOf ``axisReading_of_coordinates do
    throwErrorAt ctor "Expected the axis reading theorem"
  let h ← axisArg formula
  let eq ← whnf (← inferType h)
  unless eq.isAppOfArity ``Eq 3 do throwErrorAt formula "Expected the key equation"
  let (left, pair) ← axisProd (eq.getAppArgs[2]!)
  let (right, tag) ← axisProd pair
  let xs ← coords.getElems.mapM (fun x => axisArg x)
  let ys ← proofs.getElems.mapM (fun y => axisArg y)
  return mkAppN fn (xs ++ #[left, right, tag, h] ++ ys)

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
