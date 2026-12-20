import Holant.ResiduePhasePairedRead
import Holant.SharedTheorem

/-! A paired reading is specialized to one visit, leaving the weight and the
bond as arguments. The two masks are read from the types of the slot lifts.
This avoids elaborating the same coordinate changes in every premise. -/
set_option autoImplicit false

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open Lean Meta Elab
open Holant.Oracle.Transfer Holant.Pauli.Sites.Selection

private def pairArg (stx : Syntax) : TermElabM Expr := do
  let e ← withTransparency .default <| Term.elabTermAndSynthesize stx none
  if e.hasMVar || e.hasSorry then throwErrorAt stx "Incomplete paired reading"
  return e

private def slotMatrix (s : Expr) : TermElabM Expr := do
  let t := (← instantiateMVars (← inferType s)).consumeMData
  unless t.isAppOfArity ``SlotLift 7 do throwError "Expected a slot lift"
  return t.getAppArgs[4]!

elab "paired_reading% " reading:term:max v:term:max row:term:max i:term:max j:term:max
    a:term:max b:term:max U:term:max V:term:max r:term:max key:term:max B:term:max
    back:term:max bi:term:max left:term:max right:term:max g:term:max h:term:max
    source:term:max target:term:max compare:term:max : term => do
  let head ← instantiateMVars (← Term.elabTermAndSynthesize reading none)
  -- Elaboration can insert the next implicit coordinates. They are supplied
  -- explicitly below, so retain only the argument prefix through the field map.
  let f := mkAppN head.getAppFn (head.getAppArgs.extract 0 25)
  if f.hasMVar || f.hasSorry then
    throwErrorAt reading "Expected all parameters through the field map"
  unless f.isAppOfArity ``read_paired 25 do throwError "Expected read_paired up to the field map"
  let L ← pairArg left
  let R ← pairArg right
  let args := #[← pairArg v, ← pairArg row, ← pairArg i, ← pairArg j,
    ← pairArg a, ← pairArg b, ← pairArg U, ← pairArg V, ← pairArg r, ← pairArg key,
    ← pairArg B, ← pairArg back, ← pairArg bi, ← slotMatrix L, ← slotMatrix R,
    L, R, ← pairArg g, ← pairArg h, ← pairArg source, ← pairArg target, ← pairArg compare]
  return mkAppN f args

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
