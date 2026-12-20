import Holant.ResiduePhasePortFrame
import Holant.MachineRegisteredMaskProof

/-! Supply an actual incidence to the checked port reading. A terminal incidence
carries its vertex in the data type, while the reading uses the equivalent
vertex of the graph. The kernel can compare both presentations directly. -/
set_option autoImplicit false

namespace Holant.Oracle.Modular.TerminalProjectors.VisitBranch
open Lean Meta Elab

private def portArg (stx : Syntax) : TermElabM Expr := do
  let e ← Term.elabTermAndSynthesize stx none
  if e.hasMVar || e.hasSorry then throwErrorAt stx "Expected an elaborated argument"
  return e

elab "physical_slot% " reading:term:max v:term:max row:term:max port:term:max
    slot:term:max bound:term:max : term => do
  let f ← portArg reading
  unless f.getAppFn.isConstOf ``physical_slot_read do
    throwErrorAt reading "Expected the physical slot reading"
  return mkAppN f #[← portArg v, ← portArg row, ← portArg port, ← portArg slot, ← portArg bound]

end Holant.Oracle.Modular.TerminalProjectors.VisitBranch
