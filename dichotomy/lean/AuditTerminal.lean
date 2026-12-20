import Holant.UniformTransfer
import Holant.BouquetPassingHull
import Holant.ChannelBundlePower
import Holant.ChannelFlagBooksUnit
import Holant.ChannelFlagGaussModel
import Holant.ChannelFlagRegisteredCoverUnits
import Holant.ChannelFlagRegisteredPairedChart
import Holant.ChannelPowerWitness
import Holant.ChannelUniformGap
import Holant.ClassicalFiniteNormalizer
import Holant.ClassicalRouteNamedHistory
import Holant.ClassicalRouteNativeGuideReturn
import Holant.ClassicalRoutePrimalLifts
import Holant.ClassicalRouteProductGaugeLift
import Holant.ClassicalRouteRegroupedCatalog
import Holant.ClassicalRouteSpecializesNative
import Holant.ClassicalSiteValue
import Holant.ClassicalTerminalIdentityLines
import Holant.CookBouquet
import Holant.DichotomyTractable
import Holant.Example
import Holant.MachineFibreTerminalAnswer
import Holant.MachineFrameSelect
import Holant.MachineNormalThreshold
import Holant.MachineNumberField
import Holant.MachineOneState
import Holant.MachinePhase
import Holant.MachinePureResidual
import Holant.MachineRegisteredBond
import Holant.MachineRegisteredFibreSupport
import Holant.MachineRegisteredPadFrame
import Holant.MachineRelayPairedWire
import Holant.MachineRouteActualNative
import Holant.MachineScanExactProbe
import Holant.MachineStackCertificate
import Holant.MachineTM2Run
import Holant.MachineTerminalJointProduction
import Holant.MachineTerminalNativeProbe
import Holant.MachineTerminalPackets
import Holant.MachineTransportFrameSize
import Holant.MachineWiringMapped
import Holant.ManyFourPortSpectrum
import Holant.PackedMachineEvaluation
import Holant.PackedRecoveredTyped
import Holant.PackedSectorProduct
import Holant.PackedTerminalJointContraction
import Holant.PackedTerminalTrace
import Holant.Reduction
import Holant.ResidueOrderedMagnitude
import Holant.ResidueScanFixedProbe
import Holant.ResidueTerminalLineAlphabet
import Holant.ResidueTerminalRouteTables
import Holant.ResidueTerminalSum
import Holant.ScalarBookPairLift
import Holant.ScalarCoverBookData
import Holant.ScalarCoverBookProduct
import Holant.ScalarCoverFibreCoordinateReads
import Holant.ScalarCoverFibreMap
import Holant.ScalarCoverIntegralFibreData
import Holant.ScalarCoverRegisteredNativeRead
import Holant.ScalarCoverRelays
import Holant.ScalarCoverRouteCoordinates
import Holant.ScalarCoverRouteMatrixHEq
import Holant.ScalarCoverSeparated
import Holant.ScalarCoverUnits
import Holant.ScalarLocalLineSupport
import Holant.ScalarPairedCyclePeriod
import Holant.ScalarPairedView
import Holant.ScalarProbeParseval
import Holant.ScalarSectorIndex
import Holant.ScalarUniformFrames
import Holant.SixCommuting
import Holant.ZariskiAnalytic
import Holant.DichotomyTerminal
import Lean.Util.CollectAxioms

/-! Terminal checkpoint. Check the transitive axiom dependencies of the imported declarations.
This includes noncomputable definitions and generated theorem declarations.
The final examples check the residual evaluator and the dichotomy
with an arbitrary polynomial-time linear programming solver. -/
set_option maxHeartbeats 30000000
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
  if modules != 3812 then throwError "Unexpected project module count 3812 vs {modules}"
  if thms == 0 then throwError "No project theorem was visited"
  logInfo m!"Checked {modules} modules, {declarations} declarations, {thms} theorem declarations (including generated auxiliaries)."

#check Holant.FullDichotomy
#print axioms Holant.full_iff_easy
#print axioms Holant.hard_alternative
#print axioms Holant.Oracle.Blocks.sharedFibres
#print axioms Holant.Oracle.Blocks.frame_support
#print axioms Holant.Oracle.Blocks.frame_clear
#print axioms Holant.Oracle.Routing.Panel.terminalRoute_good
#print axioms Holant.Oracle.Routing.terminal_sum_eq
#print axioms Holant.Channel.Filtration.Data.TerminalLineAlphabet.packetCodes
#print axioms Holant.Channel.Filtration.Data.TerminalLineAlphabet.read_packet_code
#print axioms Holant.Channel.Filtration.Data.PhysicalLayout.HeadPacketReads.answer_of_comparisons
#print axioms Holant.Oracle.Chart.JointFrame.Book.sectorFrames
#print axioms Holant.Channel.Filtration.Physical.contraction_change
#print axioms Holant.Channel.Filtration.Data.terminalSectorValue_change
#print axioms Holant.Oracle.Chart.JointFrame.Aligned.coordinates
#print axioms Holant.Oracle.Transfer.NativeActual.nativeTrace_of_joint_cycles
#print axioms Holant.Quadratic.Mixed.WeylNetwork.Fibre.Placed.clear_iff_joint_cycles
#print axioms Holant.Oracle.Blocks.jointTerminal
#print axioms Holant.Oracle.Blocks.generateTerminal
#print axioms Holant.Oracle.Blocks.ofTerminal
#print axioms Holant.Channel.Filtration.Data.InputData.access_terminalFibre
#print axioms Holant.Channel.Filtration.Data.InputData.read_terminal_native_pair_projective
#print axioms Holant.Oracle.Modular.compile_label_at
#print axioms Holant.Oracle.Modular.compile_cut_at
#print axioms Holant.Oracle.Modular.exists_evaluation_model
#print axioms Holant.Oracle.Modular.with_fixed_probe

example : Holant.UniformTerminalEvaluation := Holant.uniform_terminal_evaluation

example : Holant.BookedTerminalEvaluation := Holant.terminal_evaluation

example : Holant.Oracle.LP.Solver → Holant.FullDichotomy :=
  Holant.dichotomy_using_lp

#print axioms Holant.Oracle.Modular.UniformNormalMenus.compile_seed
#print axioms Holant.Many.pass_iff_trace
#print axioms Holant.Many.matched_iff_liveWhole
#print axioms Holant.Many.Representative.hard_on_failure
#print axioms Holant.easy_of_matched
#print axioms Holant.hard_of_unmatched
#print axioms Holant.uniform_terminal_evaluation
#print axioms Holant.terminal_evaluation
#print axioms Holant.dichotomy_using_lp

#print axioms Holant.Oracle.Modular.UniformResidue.evaluation
#print axioms Holant.Oracle.Modular.UniformResidue.full_of_uniform
#print axioms Holant.Oracle.Modular.UniformResidue.transfer
#print axioms Holant.Oracle.Modular.UniformResidue.admissible_of_matched
