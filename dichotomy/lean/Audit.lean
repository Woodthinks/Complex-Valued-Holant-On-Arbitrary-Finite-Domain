import Holant
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of project declarations.
This includes noncomputable definitions and generated theorem declarations.
The final two examples check the residual evaluator and the dichotomy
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
  if thms == 0 then throwError "No project theorem was visited"
  logInfo m!"Checked {modules} modules, {declarations} declarations, {thms} theorem declarations (including generated auxiliaries)."

#check Holant.FullDichotomy
#check Holant.assemble
#check Holant.one_state_phases
#check Holant.one_state_dichotomy
#print axioms Holant.one_state_phases
#print axioms Holant.one_state_dichotomy
#print axioms Holant.Channel.Filtration.Data.InputData.pointSupport_value
#print axioms Holant.Oracle.Modular.OnLiveWhen.onLive
#print axioms Holant.Oracle.Modular.OnLiveWhen.onLive_of_nonProduct
#print axioms Holant.Many.shape_four_port
#print axioms Holant.Many.openCone_four_port
#print axioms Holant.Many.shape_orderedFour_passes
#print axioms Holant.Many.openCone_orderedFour_hull
#print axioms Holant.Many.fails_of_reflected_openCone
#print axioms Holant.Many.block_nontorsion_gadget
#print axioms Holant.Directed.PassesBase.smul
#print axioms Holant.Channel.simultaneous_power_witness
#print axioms Holant.Channel.Matched.square_gap
#print axioms Holant.Channel.bundle_square_gap
#print axioms Holant.Channel.projection_of_power_gap
#print axioms Holant.Channel.joint_rank_of_matched
#print axioms Holant.Channel.left_rank_eventually_of_domination
#print axioms Holant.Channel.expand_dominated
#print axioms Holant.Channel.four_port_rank_of_mem_closure
#print axioms Holant.Channel.nonprojection_rank_loss
#print axioms Holant.Interpolation.mem_hull_exact_rank
#print axioms Holant.Oracle.Blocks.ofActive
#print axioms Holant.Oracle.Blocks.sum_frame
#print axioms Holant.Channel.Filtration.Data.value_eq_sum_sectors
#print axioms Holant.Oracle.Routing.Program.sectorValue
#print axioms Holant.full_of_whole_and_residue
#print axioms Holant.Diagram.partition_expand
#print axioms Holant.Gauge.closure_invariant
#print axioms Holant.Detection.ordinary_iff
#print axioms Holant.Directed.ordinary_finite
#print axioms Holant.Bouquet.simultaneous
#print axioms Holant.Residues.exact_from_fields
#print axioms Holant.Bounds.field_polynomial
#print axioms Holant.Transitions.certification_terminates
#print axioms Holant.Orders.nontorsion_gadget
#print axioms Holant.Gauge.balanced_exists
#print axioms Holant.structural_alternatives
#print axioms Holant.FieldEvaluation.word_correct
#print axioms Holant.assemble
#print axioms Holant.Gauge.balanced_unique
#print axioms Holant.Directed.finite_at_minimum
#print axioms Holant.Directed.passes_closed
#print axioms Holant.Invariant.schur_weyl
#print axioms Holant.Cook.hard
#print axioms Holant.Encoding.target_linear
#print axioms Holant.CoverFamily.query
#print axioms Holant.Channel.projection_of_matched
#print axioms Holant.Quadratic.Weight.evaluate_correct

#print axioms Holant.Bouquet.dichotomy
#print axioms Holant.Bouquet.hard_gadget
#print axioms Holant.Invariant.covers_separate
#print axioms Holant.Invariant.finite_orbit_test
#print axioms Holant.Invariant.conjugate_in_cone
#print axioms Holant.Interpolation.simultaneous
#print axioms Holant.Interpolation.finite_group_supply
#print axioms Holant.Channel.powerAt_simultaneous

#print axioms Holant.Interpolation.fixed_grid
#print axioms Holant.Leverrier.gram_retraction
#print axioms Holant.Oracle.Exact.simultaneous
#print axioms Holant.Oracle.Exact.interpolate_grid
#print axioms Holant.Cook.TwoWire.hard_of_diagonal
#print axioms Holant.Channel.diagram_defect
#print axioms Holant.Channel.Mixing.gram_commuting

#print axioms Holant.Specialization.algebraic_failure
#print axioms Holant.Specialization.graph_endpoint
#print axioms Holant.Rank.prescribed
#print axioms Holant.Cook.Directed.graph_hard
#print axioms Holant.Channel.Mixing.gram_graph

#print axioms Holant.Rank.Source.compressed
#print axioms Holant.Cook.Directed.Placement.cover_gram
#print axioms Holant.Cook.Directed.Placement.cover_strict
#print axioms Holant.Cook.Directed.Placement.register_hard
#print axioms Holant.Specialization.synchronized_endpoint
#print axioms Holant.Channel.Register.compressed_obstruction
#print axioms Holant.Channel.test_choi
#print axioms Holant.Specialization.algebraic_defect
#print axioms Holant.Cook.Directed.Placement.access
#print axioms Holant.Oracle.CRT.easy
#check Holant.hard_on_covers
#print axioms Holant.hard_on_covers
#print axioms Holant.local_hardness
#check Holant.hard_alternative
#print axioms Holant.hard_alternative
#check Holant.full_iff_easy
#print axioms Holant.full_iff_easy
#print axioms Holant.Many.balanced_exists
#print axioms Holant.Many.conjugate_in_cone
#print axioms Holant.Many.balanced_start
#print axioms Holant.Many.representative_exists
#print axioms Holant.Many.Representative.exact
#print axioms Holant.Many.Representative.unique
#print axioms Holant.Many.supply_on_cover
#print axioms Holant.Cook.Directed.Placement.from_nonphysical
#check Holant.Many.hard_of_failure
#print axioms Holant.Many.hard_of_failure
#check Holant.Many.stage
#print axioms Holant.Many.stage
#print axioms Holant.Oracle.TM.builds
#print axioms Holant.Oracle.Modular.Uniform.easy
#print axioms Holant.Many.Local.ProductForm.value
#print axioms Holant.Many.Whole.contract
#print axioms Holant.Pauli.Sites.value_active
#print axioms Holant.Pauli.Sites.full
#print axioms Holant.Pauli.Sites.active_step
#print axioms Holant.Channel.Filtration.Physical.finish
#print axioms Holant.Channel.Filtration.Physical.packed_terminal
#print axioms Holant.Channel.Filtration.Atlas.Probe.rigid
#print axioms Holant.Oracle.Programmable.solve
#print axioms Holant.Oracle.Catalogued.conjunction
#print axioms Holant.Channel.Filtration.Data.InputData.reduce
#print axioms Holant.Channel.Filtration.Data.InputData.finish
#print axioms Holant.Channel.Filtration.Data.closed
#print axioms Holant.Channel.Filtration.Data.move_spec
#print axioms Holant.Channel.Filtration.Data.pick_spec
#print axioms Holant.Channel.Filtration.Packed.Closed.geometric
#print axioms Holant.Pauli.Sites.value_finest
#print axioms Holant.Pauli.Sites.local_full
#print axioms Holant.Oracle.Modular.OnClosed.easy
#print axioms Holant.Oracle.Modular.Reduced.compare_minimum
#print axioms Holant.Oracle.Modular.Reduced.vanishing
#print axioms Holant.Channel.Filtration.Packed.Below.contract_eq
#print axioms Holant.Channel.Filtration.Regular.synchronized
#print axioms Holant.Channel.Filtration.Regular.tests_cover
#print axioms Holant.Channel.Filtration.Regular.cycles_of_repeated
#print axioms Holant.Oracle.Modular.OnLive.easy
#print axioms Holant.Channel.Filtration.Regular.Transports.closed
#print axioms Holant.Transport.System.recover
#print axioms Holant.Weight.saddle
#print axioms Holant.Weight.local_faces
#print axioms Holant.Weight.face_fit
#print axioms Holant.Weight.Compatible.strong
#print axioms Holant.Weight.Compatible.optimal
#print axioms Holant.Weight.Pattern.Law.delete
#print axioms Holant.Weight.Pattern.Selection.matched
#print axioms Holant.Descent.prolong
#print axioms Holant.Channel.Filtration.Packed.Closed.residue
#print axioms Holant.Channel.Filtration.Regular.Covered.live
#print axioms Holant.Descent.Model.integral
#print axioms Holant.Descent.Model.advance
#print axioms Holant.Descent.Model.decrease
#print axioms Holant.Descent.descend
#print axioms Holant.Oracle.Modular.Reduced.normalize
#print axioms Holant.Pauli.Assembly.Included.shared
#print axioms Holant.Pauli.Assembly.Included.projection
#print axioms Holant.Channel.joint
#print axioms Holant.Cartan.simultaneous
#print axioms Holant.Cartan.Flow.reversal
#print axioms Holant.Channel.Filtration.ReplayOp.closed
#print axioms Holant.Pauli.Sites.tori
#print axioms Holant.Pauli.Sites.Toral.deletion
#print axioms Holant.Pauli.Sites.Toral.attained
#print axioms Holant.Pauli.Change.Choice.Frames.observables
#print axioms Holant.Pauli.Passage.series
#print axioms Holant.Pauli.Passage.Path.partial_iso
#print axioms Holant.Pauli.Torus.System.balance
#print axioms Holant.Many.Restart.Family.data
#print axioms Holant.Pauli.Sites.Selection.ordinary
#print axioms Holant.Pauli.Sites.Toral.projection_image
#print axioms Holant.Pauli.Sites.Toral.cover
#print axioms Holant.Pauli.Sites.Toral.determined
#print axioms Holant.Channel.Filtration.Local.Uniform.section_of_tints
#print axioms Holant.Pauli.Sites.Toral.padded_uniform
#print axioms Holant.Pauli.Sites.Toral.uniform
#print axioms Holant.Many.Restart.Menu.chart
#print axioms Holant.Oracle.Modular.Reduced.from_menus
#print axioms Holant.Pauli.Sites.Toral.preparation
#print axioms Holant.Pauli.Sites.Toral.spin_chart
#print axioms Holant.Pauli.Sites.Toral.paired_chart
#print axioms Holant.Six.uniform_bound
#print axioms Holant.Six.Has.pass
#print axioms Holant.Six.positive_power
#print axioms Holant.Six.finite_menu
#print axioms Holant.Pauli.Change.Choice.Reads.period
#print axioms Holant.Six.Rules.mixed_positive
#print axioms Holant.Six.rectangle
#print axioms Holant.Six.Rules.exchange_test
#print axioms Holant.Six.Rules.closed_test
#print axioms Holant.Six.Aligned.test
#print axioms Holant.Six.enlarged_physical
#print axioms Holant.Six.maximize
#print axioms Holant.Six.Complete.admits
#print axioms Holant.Many.Restart.Data.empirical
#print axioms Holant.Descent.prolong_rational
#print axioms Holant.Oracle.Modular.Reduced.from_rational_menus
#print axioms Holant.ClassicalSum.Scalar.full_product
#print axioms Holant.Pauli.Display.Catalog.product
#print axioms Holant.Pauli.Sites.Toral.character_direction
#print axioms Holant.Pauli.Sites.Selection.global_character
#print axioms Holant.Pauli.Sites.Selection.local_character
#print axioms Holant.PhaseFlow.Network.regular
#print axioms Holant.PhaseFlow.Network.tests
#print axioms Holant.PhaseFlow.Network.from_cover
#print axioms Holant.PhaseFlow.unwind
#print axioms Holant.Many.simultaneous_sheet
#print axioms Holant.Many.sheet_bound
#print axioms Holant.Many.balance_by_rays
#print axioms Holant.Descent.prolong_avoiding
#print axioms Holant.Oracle.Modular.Reduced.from_avoiding_menus
#print axioms Holant.Many.whole_of_directed_of_hull
#print axioms Holant.Many.Restart.Data.empiricalScan
#print axioms Holant.Channel.Filtration.Packed.Closed.paired_support
#print axioms Holant.Channel.Filtration.Data.InputData.activeProjection
#print axioms Holant.Oracle.Chart.Transfer.Record.transport_blocks
#print axioms Holant.Interpolation.hull_subset_closed_invariant_of_generic_density
#print axioms Holant.Channel.noFourPortRankLoss_map
#print axioms Holant.full_of_bouquet_hull_and_residue
#print axioms Holant.Oracle.Chart.idempotent_rank_specializes
#print axioms Holant.Oracle.Chart.Images.Range.specialize_rank
#print axioms Holant.Oracle.Chart.Transfer.Record.trace_pieces
#print axioms Holant.Oracle.Chart.Pieces.tensor_frame
#print axioms Holant.Many.Restart.EmpiricalScan.Placed.integral_menu
#print axioms Holant.PhaseFlow.Network.Factor.units_of_order
#print axioms Holant.Interpolation.closure_eq_hull_principal_neighborhoods
#print axioms Holant.Directed.passes_hull
#print axioms Holant.Directed.finite_passes_tests
#print axioms Holant.Many.whole_of_directed
#print axioms Holant.Channel.Filtration.Data.sectorValue_frames
#print axioms Holant.Channel.Filtration.Data.sectorValue_product_frames
#print axioms Holant.Oracle.Blocks.ofFibres
#print axioms Holant.Oracle.Modular.UniformNormalMenus.sparse
#print axioms Holant.Oracle.Modular.UniformNormalMenus.from_empirical
#print axioms Holant.Oracle.Modular.Normalizes.input_coordinates
#print axioms Holant.Oracle.Chart.Transfer.Record.trace_pieces_in_extension
#print axioms Holant.Oracle.Chart.Transfer.Record.search_pieces
#print axioms Holant.Oracle.Chart.Pieces.Located.search_frames
#print axioms Holant.ClassicalSum.Family.pinned_of_paired
#print axioms Holant.Pauli.Sites.Selection.spectral_in_pinned_family
#print axioms Holant.Many.Restart.Fitted.entry_toral_lift
#print axioms Holant.Many.Restart.EmpiricalScan.NormalModel.scalar_residue
#print axioms Holant.Many.Restart.EmpiricalScan.NormalModel.sum_scalar_sectors
#print axioms Holant.Oracle.Routing.Program.sectorValue_on_support
#print axioms Holant.Oracle.Chart.Projection.base_change
#print axioms Holant.Oracle.Chart.Transfer.Record.compress_projection
#print axioms Holant.Oracle.Chart.Transfer.Record.search_on_active
#print axioms Holant.Many.Restart.EmpiricalScan.uniform_period
#print axioms Holant.Pauli.Sites.Selection.loopForms_menu
#print axioms Holant.Channel.Filtration.Physical.Surveys.scale_budget
#print axioms Holant.Channel.Filtration.ReplayOp.Spin.certifies_saturated_of_blocks
#print axioms Holant.PhaseFlow.unit_retraction
#print axioms Holant.Many.Restart.Data.empiricalScan_nullary
#print axioms Holant.Many.Restart.EmpiricalScan.placed_pure_pair_forms
#print axioms Holant.Many.Restart.EmpiricalScan.Placed.gauged_phase_palette
#print axioms Holant.Many.Restart.EmpiricalScan.Placed.book_normal_menu
#print axioms Holant.Many.Restart.ChartEntry.reports_saturated_gauged
#print axioms Holant.Oracle.Chart.Pieces.match_blocks_and_axes
#print axioms Holant.Oracle.Modular.UniformNormalMenus.of_book_covers
#print axioms Holant.Channel.Filtration.Packed.named_fibre
#print axioms Holant.Oracle.Routing.Routed.good_of_place
#print axioms Holant.Pauli.Route.Rel.restrict
#print axioms Holant.Pauli.Route.menusOfRows
#print axioms Holant.Pauli.Slot.Grid.matrixSector_control
#print axioms Holant.Pauli.Sites.Selection.routeVisit
#print axioms Holant.Oracle.Transfer.ReadVisits.locally
#print axioms Holant.Oracle.Transfer.Locally.guided
#print axioms Holant.Oracle.Transfer.nonreset_iff
#print axioms Holant.Oracle.Transfer.read_pure_visit
#print axioms Holant.Pauli.Route.Comparison.ofFieldFrames
#print axioms Holant.Pauli.Route.checks_from_reads
#print axioms Holant.Oracle.Chart.Transfer.Page.read_named_projectors
#print axioms Holant.Many.Local.lineProduct_weighted_has
#print axioms Holant.Channel.Filtration.Packed.fibreValue_act
#print axioms Holant.Oracle.Modular.UniformNormalMenus.of_ordered_book_covers
#print axioms Holant.Oracle.Modular.Normalizes.ordered_magnitude_coordinates
#print axioms Holant.Pauli.Sites.Scan.ReadsGiven.padded
#print axioms Holant.Channel.Filtration.Data.InputData.scan_vertex_mask
#print axioms Holant.Oracle.Chart.Observed.retained_in_view
#print axioms Holant.Pauli.Sites.Selection.Plan.Viewed.routeRead_heq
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

example : Holant.BookedTerminalEvaluation := Holant.terminal_evaluation

example : Holant.Oracle.LP.Solver → Holant.FullDichotomy :=
  Holant.dichotomy_using_lp

#print axioms Holant.Oracle.Modular.UniformNormalMenus.compile_seed
#print axioms Holant.terminal_evaluation
#print axioms Holant.dichotomy_using_lp
#print axioms Holant.Many.directed_iff_matched
#print axioms Holant.Many.directed_iff_connected
#print axioms Holant.Many.connected_obstruction
#print axioms Holant.Many.finite_connected_tests

#print axioms Holant.Oracle.Modular.UniformResidue.evaluation
#print axioms Holant.Oracle.Modular.UniformResidue.full_of_uniform
#print axioms Holant.Oracle.Modular.UniformResidue.transfer
#print axioms Holant.Oracle.Modular.UniformResidue.admissible_of_matched

#print axioms Holant.Interpolation.complex_fixed_rational
#print axioms Holant.Directed.bouquet_integer_equations
#print axioms Holant.Directed.format_integer_equations
#print axioms Holant.Oracle.Recognition.input_exists
#print axioms Holant.Oracle.Recognition.classify
#print axioms Holant.Oracle.Recognition.recognized

#print axioms Holant.Structure.ordinary_mul
#print axioms Holant.Structure.ordinaryCone_generated
#print axioms Holant.Structure.inRow_F1_iff
#print axioms Holant.Structure.outside_rows_iff
#print axioms Holant.Structure.row_partition
#print axioms Holant.Structure.cell_partition
#print axioms Holant.BinaryFactors.failure_indecomposable
#print axioms Holant.BinaryFactors.column_alternative
#print axioms Holant.BinaryFactors.P_iff
#print axioms Holant.BinaryFactors.outside_P_bound
#print axioms Holant.Directed.bouquet_homogeneous_integer_equations
#print axioms Holant.Many.packedMatched_iff_representative
#print axioms Holant.Many.vertex_integer_equations
#print axioms Holant.Many.connected_integer_equations
#print axioms Holant.Many.finite_connected_tests_complex
#print axioms Holant.Many.directed_iff_connected_complex
#print axioms Holant.Oracle.Recognition.column_inFP
#print axioms Holant.Oracle.Recognition.select_connected
#print axioms Holant.Oracle.Recognition.select_gadget
#print axioms Holant.Oracle.Recognition.decisionCode_injective
#print axioms Holant.Oracle.Recognition.classified
#print axioms Holant.connected_test_iff
#print axioms Holant.structural_of_classified
#print axioms Holant.structural_iff_full
