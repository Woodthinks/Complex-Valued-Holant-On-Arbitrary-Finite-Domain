import Holant
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of project declarations.
This includes noncomputable definitions and generated theorem declarations.
The public endpoints are printed below. -/
open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut thms : Nat := 0
  let mut declarations : Nat := 0
  for modName in env.header.moduleNames, md in env.header.moduleData do
    unless modName.getRoot == `Holant do continue
    modules := modules + 1
    for info in md.constants do
      let n := info.name
      if let .axiomInfo _ := info then
        throwError "New axiom {n}"
      if let .thmInfo _ := info then
        thms := thms + 1
      declarations := declarations + 1
      let axs ← Lean.collectAxioms n
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "Unapproved dependency of {n} on {ax}"
  if modules != 2543 then throwError "Unexpected module count: {modules}"
  if thms == 0 then throwError "No project theorem was visited"
  logInfo m!"Checked {modules} modules, {declarations} declarations, {thms} theorem declarations (including generated auxiliaries)."

#check Holant.hard_on_covers
#print axioms Holant.hard_on_covers
#check Holant.hard_alternative
#print axioms Holant.hard_alternative
#check Holant.full_iff_easy
#print axioms Holant.full_iff_easy
#check Holant.one_state_dichotomy
#print axioms Holant.one_state_dichotomy
#check Holant.Directed.finite_passes_tests
#print axioms Holant.Directed.finite_passes_tests
#check Holant.Many.whole_of_directed
#print axioms Holant.Many.whole_of_directed
#print axioms Holant.Oracle.Extension.extend
#print axioms Holant.Oracle.Blocks.jointTerminal
#print axioms Holant.Oracle.Routing.Panel.terminalRoute_good
#print axioms Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed.clear_iff_joint_cycles
#print axioms Holant.Oracle.Routing.terminal_sum_eq
#print axioms Holant.Channel.Filtration.Data.terminalSectorValue_change
#print axioms Holant.Oracle.Modular.with_fixed_probe
