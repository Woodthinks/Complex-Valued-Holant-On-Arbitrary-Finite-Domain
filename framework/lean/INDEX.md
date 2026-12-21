# Framework module index

Each entry lists theorem names in source order. Names are relative to the namespace at their definition. Shared modules are listed in [DICHOTOMY.sha256](DICHOTOMY.sha256).

| File | Public theorems and lemmas |
|---|---|
| [ActiveState](Framework/ActiveState.lean) | `extra` |
| [ActualSystems](Framework/ActualSystems.lean) | `entry`, `binary_actual` |
| [AdjointSpace](Framework/AdjointSpace.lean) | `realizable`, `law_of_stable`, `stable`, `twice`, `anti`, `fixes` |
| [AlgebraicDrop](Framework/AlgebraicDrop.lean) | `preserve`, `smaller` |
| [AlgebraicPoint](Framework/AlgebraicPoint.lean) | `point`, `Place.algebraic`, `Place.fixed`, `place` |
| [AlgebraicSplit](Framework/AlgebraicSplit.lean) | `split` |
| [Ambiguity](Framework/Ambiguity.lean) | `character_sum`, `coordinate`, `computed_eq`, `exact_test` |
| [Arithmetic](Framework/Arithmetic.lean) | `norm_alpha`, `alpha_ne`, `fraction_not_integral`, `tag_nontorsion`, `tag_nonzero` |
| [Arity](Framework/Arity.lean) | `ordinary_eight`, `cone_eight`, `arity`, `real_conjugates`, `real_arity` |
| [Atoms](Framework/Atoms.lean) | `small_zero`, `atom`, `Sep.collect`, `pairing` |
| [AttainedRank](Framework/AttainedRank.lean) | `grid_full`, `attained`, `connection_rank` |
| [Averaging](Framework/Averaging.lean) | `avg_const`, `averaging`, `apply_fixed`, `fixed_idem`, `trace_fixed`, `common_arrow` |
| [BalanceCost](Framework/BalanceCost.lean) | `match_bound`, `size` |
| [BalancedEncoding](Framework/BalancedEncoding.lean) | `balanced_encoding` |
| [Basis](Framework/Basis.lean) | `extract`, `independent`, `basis_eq`, `expand`, `span`, `coeff_line`, `on_line`, `fourier` |
| [Bending](Framework/Bending.lean) | `unbend_transfer`, `bent`, `cone_input` |
| [BilinearCut](Framework/BilinearCut.lean) | `decomposition`, `switch`, `change_sides`, `cut_left`, `cut_right` |
| [BinaryLaw](Framework/BinaryLaw.lean) | `plus_port`, `constant_port`, `has_lift`, `constant_lift`, `invariant_shift`, `independent`, `transport`, `distinct_const` |
| [BinarySlide](Framework/BinarySlide.lean) | `two`, `binary`, `reversed` |
| [BipartiteMatching](Framework/BipartiteMatching.lean) | `opposite`, `total`, `balanced`, `equal_halves`, `colored_match` |
| [BlankEdges](Framework/BlankEdges.lean) | `covers`, `bijective`, `edges` |
| [BlankPorts](Framework/BlankPorts.lean) | `marked`, `spare`, `separate`, `padded_mark`, `supported`, `nonzero`, `algebraic`, `real` |
| [BlockCopies](Framework/BlockCopies.lean) | `summand`, `split_eval` |
| [BlockLengths](Framework/BlockLengths.lean) | `lengths` |
| [Bonds](Framework/Bonds.lean) | `update`, `close`, `identity`, `saturate`, `expansion` |
| [BondTags](Framework/BondTags.lean) | `Frame.tags`, `Frame.ends`, `Frame.identity` |
| [BoundaryProducts](Framework/BoundaryProducts.lean) | `pair`, `reverse`, `disjoin`, `bind` |
| [BouquetProbe](Framework/BouquetProbe.lean) | `read`, `necessary`, `balanced` |
| [BouquetRows](Framework/BouquetRows.lean) | `entry`, `joint_entry`, `left`, `right`, `prod_row`, `necessary_lhs`, `necessary_rhs` |
| [BoxAlphabet](Framework/BoxAlphabet.lean) | `real`, `onto`, `gate`, `bounded` |
| [BranchCharge](Framework/BranchCharge.lean) | `killed`, `branch_charge` |
| [BranchReach](Framework/BranchReach.lean) | `seeded`, `invariant`, `least`, `reversed_letter` |
| [BridgePairing](Framework/BridgePairing.lean) | `bridge_pair` |
| [Budget](Framework/Budget.lean) | `member`, `lift_input`, `empty_layer`, `rename_mem`, `twin_join` |
| [BudgetBasis](Framework/BudgetBasis.lean) | `Cost.detect`, `select`, `Menu.paid`, `Menu.free` |
| [BudgetPair](Framework/BudgetPair.lean) | `paired`, `product`, `apply_mem`, `erase` |
| [BudgetWords](Framework/BudgetWords.lean) | `Paid.reorder`, `Paid.append`, `vacant`, `Free.free_pairs`, `Free.remove`, `Free.isolate`, `Free.shift` |
| [BundleBridge](Framework/BundleBridge.lean) | `attach_change`, `twice` |
| [BundleClosure](Framework/BundleClosure.lean) | `closed`, `adjoint` |
| [BundleForward](Framework/BundleForward.lean) | `forward`, `reduce` |
| [BundleInstances](Framework/BundleInstances.lean) | `opened`, `cost` |
| [BundleKernel](Framework/BundleKernel.lean) | `straight`, `local_scalar` |
| [BundlePair](Framework/BundlePair.lean) | `pass` |
| [BundleQuery](Framework/BundleQuery.lean) | `vertices`, `marked` |
| [BundleReverse](Framework/BundleReverse.lean) | `return_value`, `backward` |
| [Bundles](Framework/Bundles.lean) | `even_label`, `expand_term`, `expand_eval`, `pack_term`, `pack_eval` |
| [BundleTests](Framework/BundleTests.lean) | `test_result`, `substitute`, `scale` |
| [Cancellation](Framework/Cancellation.lean) | `cancel_iff`, `group_fibres`, `fibre_cancel`, `surviving_type` |
| [CapRecovery](Framework/CapRecovery.lean) | `plugged`, `remove`, `product_cap`, `wire_cap`, `enlarge`, `recover`, `paired` |
| [Centralizer](Framework/Centralizer.lean) | `relative`, `commutes`, `transitive`, `common` |
| [CentralQuotient](Framework/CentralQuotient.lean) | `forget`, `kernel`, `eq_iff`, `image`, `reverse` |
| [ChainBudget](Framework/ChainBudget.lean) | `balance`, `budget` |
| [ChainCompression](Framework/ChainCompression.lean) | `short_factor`, `shorter` |
| [ChainEdges](Framework/ChainEdges.lean) | `bound_left`, `lower`, `short_initial`, `inverse` |
| [ChainSlides](Framework/ChainSlides.lean) | `forward`, `move` |
| [Characters](Framework/Characters.lean) | `Split.left_zero`, `Split.right_zero`, `Split.cross`, `Split.extend`, `Split.combine`, `Split.rank_drop`, `character_induction`, `equiv_of_character` |
| [ChargeBalance](Framework/ChargeBalance.lean) | `local_cost`, `total`, `uniform`, `at_end`, `both` |
| [ChargeFlow](Framework/ChargeFlow.lean) | `flow`, `wire`, `label_charge`, `output` |
| [ChargeLift](Framework/ChargeLift.lean) | `Projectors.remove`, `Projectors.isolate`, `Projectors.shift`, `generator`, `Projectors.word_exists`, `Projectors.lift` |
| [ChargePruning](Framework/ChargePruning.lean) | `prune_read`, `bare`, `survive`, `same_term`, `deletion` |
| [ChargeRank](Framework/ChargeRank.lean) | `Projectors.onto`, `Projectors.radical`, `Projectors.connection_rank` |
| [Charges](Framework/Charges.lean) | `opposite`, `concat`, `cancel`, `signed`, `parity`, `multiplicity`, `flipped`, `shuffle`, `spell` |
| [ChargeTest](Framework/ChargeTest.lean) | `difference`, `end_cap`, `read_bend`, `Projectors.test`, `Projectors.criterion` |
| [ClassificationExamples](Framework/ClassificationExamples.lean) | `one_label`, `prescribed`, `prescribed_arity` |
| [Clifford](Framework/Clifford.lean) | `System.change`, `System.skew`, `System.anticommute`, `System.odd`, `generators`, `odd_scalar` |
| [ClosedEquivalence](Framework/ClosedEquivalence.lean) | `common`, `matching`, `exchange_apply`, `exchange_state`, `unique`, `empty_value`, `scalar_state`, `distinct` |
| [ClosedOrbit](Framework/ClosedOrbit.lean) | `shared_sign`, `full_span`, `closed` |
| [ClosedSystems](Framework/ClosedSystems.lean) | `extensive`, `stable`, `extension`, `preserved`, `language`, `enlarge` |
| [CodeLaw](Framework/CodeLaw.lean) | `separate`, `sum_char`, `translation`, `port_move`, `port_diff`, `closed` |
| [CodeLength](Framework/CodeLength.lean) | `BinaryCode.short_sum`, `formed.append`, `formed.sum`, `Menu.short` |
| [CodeOutputs](Framework/CodeOutputs.lean) | `Law.tied`, `Law.cut`, `Law.small`, `Law.binary` |
| [CodeWiring](Framework/CodeWiring.lean) | `member`, `split_dot`, `dual_raw`, `dual_boundary` |
| [CodeWitness](Framework/CodeWitness.lean) | `Menu.extract`, `short_witness` |
| [ColumnSpan](Framework/ColumnSpan.lean) | `member`, `fixed`, `normalize`, `supported` |
| [CombineLayouts](Framework/CombineLayouts.lean) | `occupied_combine`, `vacant_combine`, `both`, `clean`, `retained` |
| [Commutant](Framework/Commutant.lean) | `left_entry`, `right_entry`, `commute`, `commutant`, `in_regular_coordinates`, `commutant_test` |
| [CommutingTrace](Framework/CommutingTrace.lean) | `tests`, `limit` |
| [Compact](Framework/Compact.lean) | `action_at`, `Saturated.compact`, `Saturated.finite` |
| [ComplementFrame](Framework/ComplementFrame.lean) | `gram`, `lift`, `capture` |
| [Condition](Framework/Condition.lean) | `Sep.cross`, `postselect`, `exchange_red`, `proportional`, `reflect_purity` |
| [Cone](Framework/Cone.lean) | `include_unit`, `zero_mem`, `closed_mul`, `closed_inv`, `closed_transpose`, `outside`, `equations`, `finite_boundary`, `singular_outside`, `one_wire_classes`, `one_wire_boundary` |
| [ConeRows](Framework/ConeRows.lean) | `unit_part`, `dominates`, `all_iff`, `direction_le`, `same_row` |
| [Conformal](Framework/Conformal.lean) | `zero`, `one`, `add`, `sub`, `smul`, `zero`, `mul`, `smul`, `unit`, `transpose`, `inv`, `norm`, `pairing` |
| [Connected](Framework/Connected.lean) | `Valid.flip`, `alternatives`, `mixed_conj`, `term_conj`, `sector_sum`, `inconsistent`, `two_sectors` |
| [ConnectedSum](Framework/ConnectedSum.lean) | `resolve`, `connected`, `components`, `marked` |
| [ConnectionSpace](Framework/ConnectionSpace.lean) | `radical`, `columns`, `coordinate`, `generator` |
| [Context](Framework/Context.lean) | `Matches.refl`, `Matches.wire`, `Matches.of_radical`, `radical_mul_right`, `radical_mul_left`, `radical_transpose`, `Represents.sandwich`, `value_congr`, `cut_congr` |
| [ContextReplacement](Framework/ContextReplacement.lean) | `proper`, `universal` |
| [Contract](Framework/Contract.lean) | `contract_size`, `read_side`, `restrict_sum`, `contract_eval` |
| [CopyPass](Framework/CopyPass.lean) | `copy_pass_ordinary`, `copy_pass` |
| [CornerWords](Framework/CornerWords.lean) | `product`, `cross`, `lift_inverse`, `fourth` |
| [CosetNetwork](Framework/CosetNetwork.lean) | `Flat.pull`, `Flat.conj`, `port_translate`, `network`, `move`, `sends`, `fixes`, `wire_flat`, `directed`, `ordinary`, `passes` |
| [CosetPass](Framework/CosetPass.lean) | `symmetric_first`, `symmetric_second`, `marginals`, `left`, `right`, `pass` |
| [CosetRows](Framework/CosetRows.lean) | `Stable.joint_eq`, `Stable.first_eq`, `Stable.second_eq`, `shared`, `same_row`, `same_col` |
| [Countable](Framework/Countable.lean) | `countable`, `isolated` |
| [Counterweights](Framework/Counterweights.lean) | `grouped`, `filled`, `fill_aux`, `dummy_count` |
| [CountingCopies](Framework/CountingCopies.lean) | `counts`, `renamed`, `combined`, `unite_size`, `unite_count`, `unite_value`, `expand_size` |
| [Critical](Framework/Critical.lean) | `large_site`, `Large.ne`, `marginal_cut`, `full`, `full_reflect`, `critical`, `Critical.size`, `Critical.witness` |
| [Crossing](Framework/Crossing.lean) | `even_actual`, `equality_front`, `mixed` |
| [Cube](Framework/Cube.lean) | `row_mem`, `check_mem`, `dot_generators`, `annihilate`, `cube_orth`, `cube_dual`, `distinct`, `no_pair`, `cube_cut` |
| [CubeBoundary](Framework/CubeBoundary.lean) | `local_code`, `local_symm`, `outer`, `labels`, `same`, `change_outer` |
| [CubeLabel](Framework/CubeLabel.lean) | `support`, `embed`, `connected`, `real`, `equal_dual`, `dual_codes`, `affine`, `flip_bit`, `invariant` |
| [Cuts](Framework/Cuts.lean) | `transpose`, `from_field`, `transfer_serial`, `mul`, `spectral_test`, `exists_exponent` |
| [CycleAssignments](Framework/CycleAssignments.lean) | `faithful`, `image`, `factor` |
| [CyclicCopy](Framework/CyclicCopy.lean) | `forward`, `backward`, `cyclic` |
| [CyclicIncidence](Framework/CyclicIncidence.lean) | `forced`, `value`, `impose` |
| [CyclicPorts](Framework/CyclicPorts.lean) | `offsets`, `success`, `reduction` |
| [CyclicQuotient](Framework/CyclicQuotient.lean) | `criterion`, `conflict`, `quotient`, `size` |
| [DecodedTable](Framework/DecodedTable.lean) | `expand_table`, `simulate` |
| [DecoderFamily](Framework/DecoderFamily.lean) | `attachment`, `full_test` |
| [DecoderStep](Framework/DecoderStep.lean) | `agrees`, `step_value`, `induction_step`, `decoders` |
| [Decoding](Framework/Decoding.lean) | `coords`, `components_ne`, `coordinates_unique`, `readTag_eq`, `readTag_inverse`, `readTag_injective` |
| [Descent](Framework/Descent.lean) | `chain_sample`, `infinite_descent`, `Rows.infinite_iff_small`, `Cut.infinite_iff_small` |
| [Detectable](Framework/Detectable.lean) | `of_regular`, `of_difference`, `nonzero`, `both`, `imply`, `some`, `all`, `witness` |
| [DeterminantTest](Framework/DeterminantTest.lean) | `filled`, `range_fill`, `regular`, `value`, `test` |
| [Diagonal](Framework/Diagonal.lean) | `mapped`, `diag_rank`, `range_iff`, `line_matrix`, `asTensor_mem`, `projectors` |
| [Difference](Framework/Difference.lean) | `step_apply`, `steps_commute`, `step_shift`, `product_step`, `lower`, `product`, `many` |
| [Dimension](Framework/Dimension.lean) | `same_plane`, `Terminal.gap` |
| [DimensionTree](Framework/DimensionTree.lean) | `unfold_step` |
| [Directions](Framework/Directions.lean) | `Controlled.mono`, `compression`, `bridge`, `translate`, `orbit_translate`, `controlled`, `table_corner` |
| [DirectRecovery](Framework/DirectRecovery.lean) | `recovery` |
| [Discrepancy](Framework/Discrepancy.lean) | `Allows.triangle`, `at_vertex`, `lower`, `wide`, `only` |
| [Distance](Framework/Distance.lean) | `reconstruct`, `word_sum`, `distance`, `even_code`, `distance_test` |
| [DistinctScalars](Framework/DistinctScalars.lean) | `powers`, `scalars` |
| [DoubledOrientation](Framework/DoubledOrientation.lean) | `size`, `gram`, `legal`, `illegal` |
| [DualCode](Framework/DualCode.lean) | `bit`, `plus_zero`, `selfsq`, `Dual.ones`, `trimmed`, `dot_join`, `balance`, `Dual.boundary` |
| [Eight](Framework/Eight.lean) | `Critical.large_pair`, `contraction`, `Critical.double`, `eight` |
| [Ends](Framework/Ends.lean) | `expanded`, `exchange` |
| [EqualityClasses](Framework/EqualityClasses.lean) | `same`, `parallel`, `injective`, `image`, `collapse` |
| [EqualityRank](Framework/EqualityRank.lean) | `determined`, `unique`, `rank` |
| [EraseEvaluation](Framework/EraseEvaluation.lean) | `packed_port`, `erased`, `incompatible` |
| [EvenCut](Framework/EvenCut.lean) | `parity`, `even` |
| [Exposure](Framework/Exposure.lean) | `tag_grade`, `load`, `top`, `high_mark`, `bound`, `exposed` |
| [Factor](Framework/Factor.lean) | `zero_iff`, `factor`, `loss`, `lower`, `gram` |
| [FieldCube](Framework/FieldCube.lean) | `block_mem`, `zero_bundle`, `move_coordinate`, `bundle_move`, `block_law`, `cube_connected`, `gate_law`, `wire_law` |
| [FieldLanguage](Framework/FieldLanguage.lean) | `tag_dual`, `label_law`, `signs`, `field_real`, `locals_dual`, `local_law` |
| [FieldOutputs](Framework/FieldOutputs.lean) | `input_binary`, `supplied`, `exact_directions`, `paired`, `large_input`, `field_first` |
| [FilledMenu](Framework/FilledMenu.lean) | `menu_real`, `menu_nonzero`, `preserves_real` |
| [FillForward](Framework/FillForward.lean) | `emit` |
| [FillGeneral](Framework/FillGeneral.lean) | `route`, `backward` |
| [FillReverse](Framework/FillReverse.lean) | `back_data`, `read`, `rejected`, `accepted` |
| [FiniteDescent](Framework/FiniteDescent.lean) | `finite_group`, `restrict`, `controls`, `intermediate`, `four`, `finite_descent`, `Frame.rank_bounds` |
| [FiniteFamily](Framework/FiniteFamily.lean) | `selection`, `vectors`, `family`, `open_failure` |
| [FiniteLift](Framework/FiniteLift.lean) | `contains`, `transpose`, `central`, `all_directions`, `finite` |
| [FiniteReduction](Framework/FiniteReduction.lean) | `bounded`, `finite` |
| [FixedArity](Framework/FixedArity.lean) | `universal`, `ternaries` |
| [FixedBalance](Framework/FixedBalance.lean) | `exact_length`, `total_zero`, `balance`, `blank_bound` |
| [FixedPadding](Framework/FixedPadding.lean) | `bipartite`, `forward`, `backward` |
| [FixedShape](Framework/FixedShape.lean) | `guard`, `real` |
| [FixedTranslation](Framework/FixedTranslation.lean) | `stays_real`, `shape`, `forward`, `reverse` |
| [FormOrbits](Framework/FormOrbits.lean) | `natural`, `standard_adjoint`, `transpose`, `transpose_stable`, `orbit_pull`, `orbits` |
| [Forms](Framework/Forms.lean) | `inv`, `right`, `tr`, `standard`, `basis`, `transported`, `realize`, `rule`, `equation`, `reverse`, `self`, `twice`, `scalar` |
| [FourBonds](Framework/FourBonds.lean) | `conjugate`, `four` |
| [FourRows](Framework/FourRows.lean) | `inside`, `cone_entry`, `outside_I`, `outside_F`, `rows` |
| [FourStates](Framework/FourStates.lean) | `algebraic`, `values` |
| [FourTransfer](Framework/FourTransfer.lean) | `entries`, `rule`, `Rule.diagonal_form`, `Rule.unit`, `diagonals` |
| [FourWiring](Framework/FourWiring.lean) | `degree`, `tables`, `recovered`, `values_eq`, `original`, `x_eval`, `factor`, `factor_xy`, `left_nonzero`, `right_nonzero` |
| [Frame](Framework/Frame.lean) | `Minimum.frame`, `swap`, `through`, `recover`, `rank`, `unit`, `full`, `saturated` |
| [FreeEnds](Framework/FreeEnds.lean) | `words_at`, `exposed` |
| [FreeValue](Framework/FreeValue.lean) | `suppress` |
| [FromHalves](Framework/FromHalves.lean) | `equivalence` |
| [FullLift](Framework/FullLift.lean) | `sheet_eq`, `unique_det`, `transported`, `rescale`, `det_one`, `recover`, `table_eq` |
| [Generation](Framework/Generation.lean) | `contains`, `generated_through`, `reconstruction`, `reconstruct_eq` |
| [Generators](Framework/Generators.lean) | `step_mem`, `pin_mem`, `growth_step`, `powers`, `infinite_classes`, `scalar_form`, `finite_classes` |
| [Glue](Framework/Glue.lean) | `vertices`, `eval_rename`, `eval_join` |
| [GluingFamily](Framework/GluingFamily.lean) | `gather_size`, `gather_eval`, `install_eval` |
| [Gram](Framework/Gram.lean) | `combine_mem`, `trace_combine`, `gram_iff`, `transport`, `gram_solution`, `gram_dimension`, `dimension_bound`, `rank_invariant` |
| [GraphPlanes](Framework/GraphPlanes.lean) | `block_gram`, `vertical`, `graph`, `cross`, `graphs_polar`, `polar_span`, `all_polar`, `of_polar` |
| [GroupBasis](Framework/GroupBasis.lean) | `law`, `unit`, `character`, `left_entry`, `left_trace`, `GroupLaw.trace_zero`, `GroupLaw.sharp_law`, `GroupLaw.sharp_one`, `GroupLaw.same_character`, `GroupLaw.coordinates`, `GroupLaw.regular` |
| [Groupoid](Framework/Groupoid.lean) | `Stable.positive`, `Corner.identities`, `descent` |
| [Half](Framework/Half.lean) | `idempotent`, `disjoint`, `positive`, `small` |
| [HalfEquivalence](Framework/HalfEquivalence.lean) | `two_terms` |
| [HalfPlanes](Framework/HalfPlanes.lean) | `complete`, `half` |
| [Hankel](Framework/Hankel.lean) | `moment_rank`, `mem_support`, `count_ne`, `moments`, `hankel_rank`, `hankel_le_one_iff`, `joint_test` |
| [HardCell](Framework/HardCell.lean) | `positive_label`, `failure`, `hard_Q` |
| [Height](Framework/Height.lean) | `log_product`, `exposed`, `opposite` |
| [Hidden](Framework/Hidden.lean) | `positive_entry`, `fixed`, `flat`, `connected`, `has_copy`, `fails`, `hidden` |
| [HighInputs](Framework/HighInputs.lean) | `input_eval`, `copy_connected`, `copy_Q`, `six_H`, `a3_val`, `a3_cuts`, `triple_not_paired`, `triple_witness` |
| [Hyperbolic](Framework/Hyperbolic.lean) | `bit_sum`, `wire_grade`, `pair_read`, `pair_grade`, `strand_grade` |
| [IdentityLayer](Framework/IdentityLayer.lean) | `homogeneous`, `table`, `span_eq`, `reduce` |
| [Incompatible](Framework/Incompatible.lean) | `scalar`, `copied`, `conflict_eq`, `unit`, `nonscalar` |
| [IndependentContexts](Framework/IndependentContexts.lean) | `Context.jointly`, `step` |
| [IndexedModels](Framework/IndexedModels.lean) | `read_rename`, `read_join`, `read_mem`, `read_close` |
| [Insertion](Framework/Insertion.lean) | `weight_change`, `entry`, `pull_slots`, `pull`, `trace_ext`, `pull_cut` |
| [Interpolation](Framework/Interpolation.lean) | `fixed`, `symmetric_power`, `dimension`, `short_sample` |
| [Involution](Framework/Involution.lean) | `split`, `normalize`, `dimensions`, `action`, `nontrivial` |
| [Isoclinic](Framework/Isoclinic.lean) | `positive_scalar`, `gram_ne`, `scalar_rank`, `normalize`, `translate`, `isoclinic`, `orthogonal_inverse` |
| [Isometry](Framework/Isometry.lean) | `pivot`, `orthogonal_factor`, `compressed_dimension` |
| [IteratedQuotient](Framework/IteratedQuotient.lean) | `trans`, `terminal`, `empty` |
| [JointMask](Framework/JointMask.lean) | `is_proper`, `joint_proper`, `distinct_tail`, `joint_good`, `twice` |
| [JointPoint](Framework/JointPoint.lean) | `joint` |
| [JointQueries](Framework/JointQueries.lean) | `sample_graph`, `joint_queries` |
| [JointWords](Framework/JointWords.lean) | `combine`, `joint` |
| [JordanExtension](Framework/JordanExtension.lean) | `image_power`, `image_vanish`, `grow_basis` |
| [JordanGram](Framework/JordanGram.lean) | `zero_row`, `nilpotent`, `source`, `target`, `adjacent` |
| [JordanLifts](Framework/JordanLifts.lean) | `image_rule`, `terminals`, `preimages` |
| [JordanMatrix](Framework/JordanMatrix.lean) | `coordinates`, `similar`, `chains` |
| [JordanSteps](Framework/JordanSteps.lean) | `flip`, `column`, `row`, `shift_left`, `shift_right`, `raise_left`, `raise_right` |
| [LabelInclusion](Framework/LabelInclusion.lean) | `raise`, `restrict` |
| [LateLevel](Framework/LateLevel.lean) | `below`, `connected`, `background`, `input`, `level` |
| [LateMenu](Framework/LateMenu.lean) | `word_alg`, `values`, `span`, `allows`, `recover`, `factors` |
| [LateOrbit](Framework/LateOrbit.lean) | `Pair.closed`, `complete` |
| [LatePass](Framework/LatePass.lean) | `limits`, `old_pass`, `new_pass` |
| [LayoutLabels](Framework/LayoutLabels.lean) | `relabel`, `encode`, `decoded` |
| [Leading](Framework/Leading.lean) | `leading`, `leading_power` |
| [LeastRank](Framework/LeastRank.lean) | `in_span`, `Nondegenerate.detect`, `Nondegenerate.total_detected`, `make_projector`, `minimum`, `full_rank` |
| [LetterPairs](Framework/LetterPairs.lean) | `Has.reorder`, `word_concat`, `Has.append`, `vacuum`, `Projectors.free_pairs` |
| [Letters](Framework/Letters.lean) | `nz`, `vu`, `uv`, `scale_ne`, `read_apply`, `delta`, `expand`, `pair_read` |
| [LetterWiring](Framework/LetterWiring.lean) | `compatible_port`, `summand` |
| [Lift](Framework/Lift.lean) | `Represents.step_rep`, `Represents.lift`, `projector`, `Represents.dimension`, `Represents.full` |
| [LiftedBasis](Framework/LiftedBasis.lean) | `extend`, `independent`, `lift_basis` |
| [LightPair](Framework/LightPair.lean) | `rule`, `integral`, `anchors` |
| [LinearReadout](Framework/LinearReadout.lean) | `readout` |
| [Lines](Framework/Lines.lean) | `Thin.rank`, `partial_permutation`, `thin_iff`, `rank_readout` |
| [LoadCounting](Framework/LoadCounting.lean) | `total`, `degrees`, `ends`, `tight` |
| [LoadVanishing](Framework/LoadVanishing.lean) | `vanish`, `occupied` |
| [LocalFrame](Framework/LocalFrame.lean) | `holds`, `charts`, `gram`, `regular_entry` |
| [LocalPairs](Framework/LocalPairs.lean) | `matching_dual`, `straight`, `layout_dual`, `through` |
| [LongerChains](Framework/LongerChains.lean) | Definitions |
| [LowerTables](Framework/LowerTables.lean) | `active_choice`, `resolved`, `identical`, `extremes` |
| [ManyPorts](Framework/ManyPorts.lean) | `positions_total`, `scale_pair`, `read_many`, `Projectors.many_test` |
| [Marginal](Framework/Marginal.lean) | `side_pair`, `mem_both`, `card_both`, `both_mono`, `paste_pair`, `side_paste`, `marginal_pair`, `marginal_on`, `marginal_ne`, `sum_paste`, `nested`, `partial_trace` |
| [Mask](Framework/Mask.lean) | `extract` |
| [MaskFactors](Framework/MaskFactors.lean) | `strand_switch`, `triple_switch`, `pair_switch`, `binary_accept`, `allowed_accept` |
| [MaskSplit](Framework/MaskSplit.lean) | `port_swap`, `global`, `splits` |
| [MatrixList](Framework/MatrixList.lean) | `closed`, `reverse`, `mem_binary`, `binary_reverse`, `gen`, `rev`, `into`, `section_binary` |
| [MatrixSection](Framework/MatrixSection.lean) | `even_size`, `sums`, `lift_even`, `image` |
| [Menu](Framework/Menu.lean) | `available`, `factors`, `realize`, `included`, `factor_product` |
| [Minimum](Framework/Minimum.lean) | `Term.compression`, `compression_equivalent`, `minimum` |
| [MinorChange](Framework/MinorChange.lean) | `split_transfer`, `indecomposable_of_transform` |
| [MinorTests](Framework/MinorTests.lean) | `minor`, `nonsplit`, `indecomposable`, `nonpairing`, `scaled`, `reflect_indecomposable`, `reflect_nonpairing` |
| [MixedEdges](Framework/MixedEdges.lean) | `fill_size`, `fill_eval` |
| [MixedPairs](Framework/MixedPairs.lean) | `mixed`, `mirror`, `pair` |
| [Modes](Framework/Modes.lean) | `intertwines`, `mem_modes`, `full_bound`, `blocks_exist`, `expansion` |
| [Moment](Framework/Moment.lean) | `changed`, `coordinates`, `accessor`, `quadratic` |
| [Multiplicity](Framework/Multiplicity.lean) | `order_bound`, `batch`, `regroup` |
| [NetworkSystem](Framework/NetworkSystem.lean) | `all_inputs`, `glue`, `wiring` |
| [Nilpotent](Framework/Nilpotent.lean) | `moments`, `nilpotent`, `reduce` |
| [NilpotentBasis](Framework/NilpotentBasis.lean) | `adapted_of_power`, `jordan`, `basis` |
| [NoLargest](Framework/NoLargest.lean) | `first_even`, `second_even`, `identical`, `identity_only`, `grows`, `no_largest`, `no_common` |
| [Nonbridge](Framework/Nonbridge.lean) | `commutes`, `select` |
| [NormalizerTest](Framework/NormalizerTest.lean) | `acts`, `normalizes`, `permutation`, `admissible` |
| [NullCover](Framework/NullCover.lean) | `cancel_one`, `cancel_all`, `eval_lifted`, `vanishes`, `null_values`, `null_pass` |
| [ObservableEquivalence](Framework/ObservableEquivalence.lean) | `canonical`, `equivalence` |
| [ObservableGroup](Framework/ObservableGroup.lean) | `faith`, `projective_faith`, `faithful_zero` |
| [ObservableTests](Framework/ObservableTests.lean) | `swap`, `tests`, `kernel`, `eq_iff`, `separates` |
| [ObservableWire](Framework/ObservableWire.lean) | `off_edges`, `uniform_test`, `observed_scale`, `observable` |
| [ObservationIso](Framework/ObservationIso.lean) | `enough`, `isomorphism`, `sizes`, `opposite` |
| [OccurrenceCycles](Framework/OccurrenceCycles.lean) | `constant`, `along`, `atCycle`, `within`, `consistent` |
| [Odd](Framework/Odd.lean) | `odd_count`, `grouping`, `ordinary`, `vertex_bounds` |
| [OddAlphabet](Framework/OddAlphabet.lean) | `cardinal`, `designated`, `preserves_real`, `unary` |
| [OddBackward](Framework/OddBackward.lean) | `route`, `backward` |
| [OddClosing](Framework/OddClosing.lean) | `test`, `full`, `diagram_test`, `odd_input` |
| [OddEncoding](Framework/OddEncoding.lean) | `presentation` |
| [OddForward](Framework/OddForward.lean) | `linear`, `forward` |
| [OddReverse](Framework/OddReverse.lean) | `rejected`, `accepted` |
| [OddWitness](Framework/OddWitness.lean) | `table_image`, `full_span`, `ordinary_unary` |
| [OmitIdentities](Framework/OmitIdentities.lean) | `omit_wire`, `normalize` |
| [OneMask](Framework/OneMask.lean) | `at_mark`, `at_site`, `at_joint`, `joint_port`, `one_mask`, `triple_T` |
| [OnePortMaps](Framework/OnePortMaps.lean) | `one_site`, `update_column`, `unchanged` |
| [OneQuery](Framework/OneQuery.lean) | `growth`, `Over.add`, `Over.mul`, `eval_over`, `one_query`, `component_code` |
| [OnlyCore](Framework/OnlyCore.lean) | `forced` |
| [OpenMap](Framework/OpenMap.lean) | `pack_pin`, `inject`, `consistent`, `supported`, `coequal`, `open_map` |
| [OpenQuery](Framework/OpenQuery.lean) | `connected_query`, `one_edge`, `size` |
| [OpenTrace](Framework/OpenTrace.lean) | `trace_pair`, `realize`, `ordinary` |
| [OrbitBlocks](Framework/OrbitBlocks.lean) | `fixed`, `stamped`, `supported`, `balanced`, `connector` |
| [OrbitCoordinates](Framework/OrbitCoordinates.lean) | `readout`, `translated` |
| [Order](Framework/Order.lean) | `root`, `root_ne`, `power_apply`, `diag_of_order`, `ratios_of_order`, `common`, `criterion` |
| [OrderTwo](Framework/OrderTwo.lean) | `normal`, `hyperbolic`, `alternatives` |
| [Ordinary](Framework/Ordinary.lean) | `retract`, `ordinary_corner`, `Least.gram`, `Least.high`, `compressed_row`, `Frame.realize_symmetric` |
| [OrdinaryDiagrams](Framework/OrdinaryDiagrams.lean) | `empty`, `wire`, `disjoint`, `cap` |
| [OrdinaryHalves](Framework/OrdinaryHalves.lean) | `common_basis` |
| [OrdinaryWords](Framework/OrdinaryWords.lean) | `row`, `legal`, `expansion`, `finite_menu` |
| [OrientationList](Framework/OrientationList.lean) | `shortlist`, `subset`, `two` |
| [Orientations](Framework/Orientations.lean) | `admissible`, `reorient`, `directed` |
| [OrientationSupport](Framework/OrientationSupport.lean) | `inactive`, `compare` |
| [OrthogonalPieces](Framework/OrthogonalPieces.lean) | `Coordinates.orthogonal`, `extract`, `resolved` |
| [PackedInput](Framework/PackedInput.lean) | `source_size`, `raw_source`, `input` |
| [PackedStates](Framework/PackedStates.lean) | `single_read`, `single_word`, `card`, `block_pos`, `capacity`, `least` |
| [PaddedAlphabet](Framework/PaddedAlphabet.lean) | `raw_algebraic`, `raw_real`, `present` |
| [Padding](Framework/Padding.lean) | `free`, `balance`, `padding` |
| [PaddingLength](Framework/PaddingLength.lean) | `positive`, `decomposed`, `congruent`, `divides`, `dummy`, `odd`, `length` |
| [PairCharge](Framework/PairCharge.lean) | `keeps`, `zero_pair`, `pair_charge` |
| [PairRank](Framework/PairRank.lean) | `analysis_synth`, `synth_analysis`, `tensor_mul`, `tensor_one`, `residual_eq`, `rebuild`, `array_rank`, `pair_rank` |
| [PairTensor](Framework/PairTensor.lean) | `transformed`, `nonzero`, `valid_pair` |
| [ParallelDiagram](Framework/ParallelDiagram.lean) | `size`, `parallel_eval`, `fill_size`, `fill_eval` |
| [ParallelObservation](Framework/ParallelObservation.lean) | `many`, `replicate` |
| [ParityFrame](Framework/ParityFrame.lean) | `scalar`, `orthogonal`, `even`, `pair` |
| [PartialInverse](Framework/PartialInverse.lean) | `positive_cancel`, `Stable.corner` |
| [PartialRanks](Framework/PartialRanks.lean) | `ranks`, `size`, `intersection` |
| [Partition](Framework/Partition.lean) | `first_unique`, `partition`, `four_iff`, `column_readout`, `pairing_inputs`, `first_bound`, `pass_of_cell` |
| [PathContract](Framework/PathContract.lean) | `shorten`, `contract` |
| [PathEnds](Framework/PathEnds.lean) | `lands`, `incidence`, `dichotomy` |
| [PathFour](Framework/PathFour.lean) | `four`, `passes`, `fourPairs` |
| [PathNetwork](Framework/PathNetwork.lean) | `close`, `network`, `binary`, `two`, `wire`, `diagram` |
| [PathProducts](Framework/PathProducts.lean) | `change`, `vertices`, `all` |
| [PatternBits](Framework/PatternBits.lean) | `covers`, `induces` |
| [PatternChange](Framework/PatternChange.lean) | `composite`, `vanish`, `paired` |
| [PatternRecovery](Framework/PatternRecovery.lean) | `length`, `complete`, `propagate` |
| [PauliCube](Framework/PauliCube.lean) | `distinct`, `count`, `unit`, `classes`, `cell`, `pauli_cube` |
| [Peak](Framework/Peak.lean) | `frame_rank`, `mode_zero`, `peak_frame`, `peak_ne`, `peak_mul`, `peak_rank`, `gram_peak` |
| [Peel](Framework/Peel.lean) | `pair`, `peel`, `constant` |
| [PersistentCells](Framework/PersistentCells.lean) | `witness_le`, `indecomposable_le`, `witnesses`, `has_four`, `same_first`, `column`, `invariant`, `adjunction` |
| [PersistentRows](Framework/PersistentRows.lean) | `single`, `powers`, `cuts`, `groups`, `all_rows`, `first_row` |
| [Phase](Framework/Phase.lean) | `next_flip`, `phase_flip`, `matrix_real`, `v_mul`, `contract` |
| [Pinned](Framework/Pinned.lean) | `paired_dot`, `paired_affine`, `light_x` |
| [PointEvaluation](Framework/PointEvaluation.lean) | `eval`, `original`, `ordinary`, `entries`, `matrix` |
| [PointLaws](Framework/PointLaws.lean) | `known`, `assign`, `Rel.algebraic`, `Rel.single`, `Rel.mul`, `Rel.congr`, `Rel.sum`, `Rel.prod` |
| [PolarBasis](Framework/PolarBasis.lean) | `form_self`, `perp_span`, `self_ne`, `System.independent`, `orthogonal_system` |
| [Port](Framework/Port.lean) | `first_apply`, `second_apply`, `compatible`, `common_dimension`, `dimension_formula`, `count_on`, `count` |
| [PortActions](Framework/PortActions.lean) | `evaluate`, `column_test`, `identity`, `linear`, `scale`, `sequential`, `parallel` |
| [PortCone](Framework/PortCone.lean) | `obstruction`, `InCone.witness`, `InCone.start`, `InCone.mirror`, `InCone.parallel`, `InCone.reduce` |
| [PortCoordinates](Framework/PortCoordinates.lean) | `basis`, `radical` |
| [PortLayouts](Framework/PortLayouts.lean) | `layout`, `pins`, `at_port`, `left`, `right`, `proper`, `count` |
| [PortQuotient](Framework/PortQuotient.lean) | `agree_factor`, `quotient`, `shrink` |
| [PortRank](Framework/PortRank.lean) | `rank_blocks`, `rank` |
| [Ports](Framework/Ports.lean) | `On.mono`, `On.sep`, `On.away`, `Sep.mul`, `Sep.scale`, `Sep.unscale`, `Sep.pin`, `Sep.inter`, `paste_compl`, `Sep.compl`, `Sep.union`, `Sep.diff`, `restrict` |
| [Positive](Framework/Positive.lean) | `light_y`, `natural`, `scalar_y` |
| [PowerAlphabet](Framework/PowerAlphabet.lean) | `degree`, `weights`, `compress`, `expand_eval` |
| [Prescribed](Framework/Prescribed.lean) | `prescribed`, `beyond` |
| [PrescribedMonoid](Framework/PrescribedMonoid.lean) | `restrict`, `copy`, `interaction`, `fails`, `obstruction`, `prescribe` |
| [Primary](Framework/Primary.lean) | `proj_mem`, `proj_out`, `decompose`, `project` |
| [ProductMenu](Framework/ProductMenu.lean) | `xalg`, `yalg`, `data`, `signs`, `flat` |
| [ProductPass](Framework/ProductPass.lean) | `covers`, `passes` |
| [Products](Framework/Products.lean) | `product`, `apply_mem`, `erase` |
| [ProductTable](Framework/ProductTable.lean) | `generator`, `carried`, `product_table` |
| [ProductTest](Framework/ProductTest.lean) | `arguments`, `loops`, `separate`, `three`, `balance`, `weights`, `ordinary` |
| [ProductValue](Framework/ProductValue.lean) | `paths`, `first`, `values`, `fixed`, `passes`, `second` |
| [ProfileInduction](Framework/ProfileInduction.lean) | `induction`, `spans`, `ext`, `rank` |
| [Projection](Framework/Projection.lean) | `two`, `at_two`, `even_of_le` |
| [ProjectionQuery](Framework/ProjectionQuery.lean) | `certified`, `span_query` |
| [Projective](Framework/Projective.lean) | `action_scalar`, `action_scale`, `action_defined`, `action_eq_one_iff`, `action_eq_iff`, `finiteOrder_iff`, `finite_classes_iff_action`, `order_of_finite`, `finite_iff`, `uniform` |
| [ProjectiveForms](Framework/ProjectiveForms.lean) | `stable_iff`, `related_iff`, `complete`, `compare`, `finite_laws` |
| [Projector](Framework/Projector.lean) | `Stable.available`, `chain_word`, `Stable.queries` |
| [PureSlots](Framework/PureSlots.lean) | `propagate`, `pure`, `split_slots`, `any_arity` |
| [Purity](Framework/Purity.lean) | `squares`, `positive`, `sep_iff`, `diag_ne` |
| [Queries](Framework/Queries.lean) | `prescribed`, `mixed_tag`, `unsigned`, `free_choice`, `fixed_tag`, `exchange`, `two_queries` |
| [QueryContext](Framework/QueryContext.lean) | `read`, `diagram` |
| [QuerySupply](Framework/QuerySupply.lean) | `ordinary`, `menu` |
| [QuotientGluing](Framework/QuotientGluing.lean) | `exact`, `permute_view`, `glue_view`, `exchange_permute`, `exchange_glue` |
| [RadicalChannels](Framework/RadicalChannels.lean) | `Frame.core_symm`, `Frame.core_idem`, `Frame.core_in`, `Frame.rad_in`, `Frame.rad_out`, `Frame.dark_symm`, `Frame.dark_out`, `Frame.resolve` |
| [RadicalIdeal](Framework/RadicalIdeal.lean) | `Seen.add`, `Seen.smul`, `shift`, `Seen.relabel`, `Seen.parallel`, `scalar` |
| [RankDouble](Framework/RankDouble.lean) | `Phi_mul`, `Phi_trace`, `rank_factor`, `Phi_rank`, `J_sq`, `transpose`, `signed_mul` |
| [RankQuery](Framework/RankQuery.lean) | `answer`, `oriented`, `rank_factor`, `symmetric_factor` |
| [RawInstances](Framework/RawInstances.lean) | `list_size`, `list_value` |
| [Ray](Framework/Ray.lean) | `Graded.pow`, `Detects.cross`, `gap_dvd`, `ray`, `detector`, `one_sample` |
| [ReachCommutator](Framework/ReachCommutator.lean) | `Centre.letter`, `Centre.path`, `Centre.agree`, `Centre.commute` |
| [ReachedQuotient](Framework/ReachedQuotient.lean) | `available`, `Frame.idem`, `Frame.onto`, `Frame.kernel`, `Frame.radical` |
| [ReachedReduction](Framework/ReachedReduction.lean) | `preserved`, `quotient`, `descent` |
| [ReachStages](Framework/ReachStages.lean) | `step`, `bounded`, `stopped`, `reaches` |
| [RealCone](Framework/RealCone.lean) | `mem_points`, `closed_points`, `inverse`, `closed_total` |
| [RealDescent](Framework/RealDescent.lean) | `terminal`, `closed`, `read`, `full`, `conformal`, `trace_formula`, `rank_exit` |
| [Realification](Framework/Realification.lean) | `plus`, `minus`, `flip`, `sqrt_ne`, `sqrt_sq`, `expansion`, `all_zero`, `one_bit`, `inverse`, `image_iff`, `tagged` |
| [Realizes](Framework/Realizes.lean) | `Realizes.flip`, `Realizes.start`, `Realizes.reduce`, `Realizes.witness` |
| [RealSpectrum](Framework/RealSpectrum.lean) | `gram_form`, `one`, `scalar`, `mul`, `pow`, `diag`, `inj`, `top_mem` |
| [RectangularExpansion](Framework/RectangularExpansion.lean) | `summand`, `evaluation` |
| [RectangularGraph](Framework/RectangularGraph.lean) | `answer`, `size`, `ordinary` |
| [RectangularPorts](Framework/RectangularPorts.lean) | `expanded` |
| [RectangularRank](Framework/RectangularRank.lean) | `entries`, `supply`, `factors`, `compression` |
| [RectangularReturn](Framework/RectangularReturn.lean) | `returning`, `compression_return` |
| [Recurrence](Framework/Recurrence.lean) | `killed`, `map_step`, `map_applyList`, `unwind`, `back`, `window` |
| [ReducedEnds](Framework/ReducedEnds.lean) | `location`, `small` |
| [Regular](Framework/Regular.lean) | `mixed`, `diagonal_eval`, `sharp_independent`, `diagonal_dimension`, `sharp_membership`, `supplied_le`, `regular_test` |
| [RemoveSilent](Framework/RemoveSilent.lean) | `contracted`, `split`, `remove` |
| [ReplaceLabels](Framework/ReplaceLabels.lean) | `present`, `instance_of`, `rewrite` |
| [Representative](Framework/Representative.lean) | `injective` |
| [ResidueSupport](Framework/ResidueSupport.lean) | `zero`, `sum`, `zero_iff`, `empty_value`, `finite` |
| [Resolvent](Framework/Resolvent.lean) | `Allows.cost`, `Allows.resolve` |
| [Resolving](Framework/Resolving.lean) | `pure`, `cap`, `wire`, `high_support`, `possibilities`, `decided` |
| [ReturnCriterion](Framework/ReturnCriterion.lean) | `returns`, `return_test`, `traces` |
| [ReturnCut](Framework/ReturnCut.lean) | `inverse`, `plug_eval`, `monomial` |
| [ReturnLines](Framework/ReturnLines.lean) | `nonzero`, `root`, `visible`, `left`, `follow` |
| [Returns](Framework/Returns.lean) | `hit`, `cycle`, `returned` |
| [ReturnTest](Framework/ReturnTest.lean) | `of_identity`, `at_power`, `test`, `zero` |
| [RootMatrix](Framework/RootMatrix.lean) | `lift`, `move`, `adjoint`, `square` |
| [RootStep](Framework/RootStep.lean) | `scalar`, `extend`, `monic` |
| [Rotation](Framework/Rotation.lean) | `degree`, `inputs`, `surjective`, `diagram`, `ordinary` |
| [Rows](Framework/Rows.lean) | `row_iff`, `partition`, `one_wire`, `infinite_test`, `power_test`, `inverse_of_finite`, `identity`, `defined`, `row_infinite`, `row_finite`, `refinement` |
| [SameTable](Framework/SameTable.lean) | `flat_degree`, `flat_x`, `flat_clean`, `flat_eval`, `replacement`, `inclusion`, `same_table` |
| [SameWiring](Framework/SameWiring.lean) | `same`, `combined` |
| [Sample](Framework/Sample.lean) | `sample`, `cycle_reconstruction`, `cycle_sample` |
| [SampledConnection](Framework/SampledConnection.lean) | `grid_rank`, `measure_injective` |
| [SampleWords](Framework/SampleWords.lean) | `serial_size`, `serial_transfer`, `generators` |
| [Saturated](Framework/Saturated.lean) | `sub_total`, `boundary_total`, `total_saturated`, `Saturated.smul`, `Saturated.closed`, `Saturated.chains`, `transpose_total`, `Saturated.periodic` |
| [ScalarExit](Framework/ScalarExit.lean) | `exit`, `cycle_or_branch` |
| [ScalarShadow](Framework/ScalarShadow.lean) | `periodic_scalar`, `moments` |
| [SealWires](Framework/SealWires.lean) | `cap_port`, `size`, `eval` |
| [SectorEdges](Framework/SectorEdges.lean) | `edge_sum`, `constant`, `monochrome` |
| [SectorMark](Framework/SectorMark.lean) | `same_piece`, `mark` |
| [Sectors](Framework/Sectors.lean) | `states`, `group_by_vertex`, `group_by_edge` |
| [SectorSum](Framework/SectorSum.lean) | `sum_label`, `expand` |
| [Selection](Framework/Selection.lean) | `part_disjoint`, `part_mem`, `complement`, `select` |
| [SeparateHull](Framework/SeparateHull.lean) | `separate` |
| [SeparateIdentities](Framework/SeparateIdentities.lean) | `contracted`, `all_original` |
| [Separation](Framework/Separation.lean) | `Separates.recovery`, `Separates.independent`, `Separates.decode`, `exact_support`, `strict_descent` |
| [Serial](Framework/Serial.lean) | `block_mul`, `trace_block`, `serial_open`, `serial_closed` |
| [Sharp](Framework/Sharp.lean) | `count_products`, `mem_products`, `mixed`, `chain_annihilator`, `queries` |
| [Sharpness](Framework/Sharpness.lean) | `pair_cut`, `low`, `first`, `sharpness` |
| [ShortDimension](Framework/ShortDimension.lean) | `dimension`, `decreases` |
| [ShortMetric](Framework/ShortMetric.lean) | `intertwine`, `correct_metric`, `restriction` |
| [ShortSupport](Framework/ShortSupport.lean) | `supported`, `eliminates`, `no_short` |
| [SignAction](Framework/SignAction.lean) | `equality`, `closed`, `output` |
| [SignAlphabet](Framework/SignAlphabet.lean) | `input`, `is_real`, `vanishes`, `no_unary` |
| [SignatureReplacement](Framework/SignatureReplacement.lean) | `replacement_size`, `replacement_value`, `simulate` |
| [SignBalance](Framework/SignBalance.lean) | `parity`, `reversed`, `reverse`, `singleton_overlap`, `balanced` |
| [SignCharges](Framework/SignCharges.lean) | `plus`, `spare`, `nonzero`, `neutral` |
| [SignCoefficients](Framework/SignCoefficients.lean) | `algebraic_bit`, `block_alg`, `algebraic`, `block_conj`, `real` |
| [SignCut](Framework/SignCut.lean) | `crossed`, `indecomposable` |
| [Signed](Framework/Signed.lean) | `local_pair`, `rho_binary`, `rank_signed`, `pure_cycle` |
| [SignExpansion](Framework/SignExpansion.lean) | `expansion`, `contribution`, `evaluate` |
| [SignLift](Framework/SignLift.lean) | `value`, `supported`, `same`, `recover`, `present` |
| [SignLoops](Framework/SignLoops.lean) | `same_sign`, `self_loop` |
| [SignMatching](Framework/SignMatching.lean) | `end_sign`, `assignment_injective`, `closed`, `valid_iff`, `value_one` |
| [SignPlanes](Framework/SignPlanes.lean) | `bit`, `pairing` |
| [SignPropagation](Framework/SignPropagation.lean) | `settles`, `closed`, `seed` |
| [SignSearch](Framework/SignSearch.lean) | `across`, `coverage`, `correct`, `finds` |
| [SignTable](Framework/SignTable.lean) | `condition`, `off_diagonal`, `uniform`, `scalar`, `orbit`, `table`, `row` |
| [Silent](Framework/Silent.lean) | `killed`, `zero`, `remove`, `vanished` |
| [SilentVertices](Framework/SilentVertices.lean) | `augmented`, `remains`, `augment_eval` |
| [SimulationSize](Framework/SimulationSize.lean) | `linear`, `realizes` |
| [Simultaneous](Framework/Simultaneous.lean) | `partner`, `pairing`, `transported` |
| [SimultaneousGluing](Framework/SimultaneousGluing.lean) | `Together.permute`, `Together.one_side`, `Together.join` |
| [Sixteen](Framework/Sixteen.lean) | `card`, `sixteen`, `mixed`, `all_cells` |
| [SlidingAlgebra](Framework/SlidingAlgebra.lean) | `unit`, `Centre.scale`, `Centre.plus`, `Centre.sub`, `Centre.mul`, `Centre.power`, `abelian` |
| [SlidingAlternatives](Framework/SlidingAlternatives.lean) | `Centre.stable`, `projector`, `alternatives` |
| [SlidingInduction](Framework/SlidingInduction.lean) | `descent`, `vanishes` |
| [SlotCommutator](Framework/SlotCommutator.lean) | `Slides.site`, `Slides.reverse`, `Slides.mul`, `exchange`, `three`, `commute_column` |
| [SmallWords](Framework/SmallWords.lean) | `bits_val`, `flip_tick`, `Dual.tied`, `Dual.even`, `Dual.separate`, `Dual.short` |
| [Spaces](Framework/Spaces.lean) | `diagram`, `label`, `empty`, `change`, `paired` |
| [SpanTest](Framework/SpanTest.lean) | `expand`, `expansion` |
| [SpecialLift](Framework/SpecialLift.lean) | `unit`, `normalize`, `nonzero`, `fibre`, `signs`, `boolean` |
| [Spectral](Framework/Spectral.lean) | `torsion_of_equal`, `log_mul`, `statistics`, `periodic_of_powers`, `criterion` |
| [SplitAlgorithm](Framework/SplitAlgorithm.lean) | `two_way`, `singular` |
| [SplitHead](Framework/SplitHead.lean) | `outputs`, `detector` |
| [SplitProjector](Framework/SplitProjector.lean) | `Proper.complement`, `Proper.piece`, `Proper.orthogonal`, `Proper.resolves`, `Proper.sizes` |
| [SplitterOrder](Framework/SplitterOrder.lean) | `first`, `rest`, `up`, `down` |
| [SplitterRule](Framework/SplitterRule.lean) | `before`, `after`, `correct`, `one_output`, `only_output` |
| [Stable](Framework/Stable.lean) | `tail_mem`, `stabilizes`, `exists_stable`, `comm`, `acts`, `acts_self`, `idempotent`, `cancel_many`, `recover` |
| [StableDimension](Framework/StableDimension.lean) | `stable_min`, `nil_iff`, `stable_rank`, `halves` |
| [States](Framework/States.lean) | `term`, `relabel`, `equal_fibres`, `quotient`, `inclusion_pair`, `on_image`, `off_image`, `zero_extension` |
| [Subdivision](Framework/Subdivision.lean) | `old_vertex`, `new_vertex`, `bipartite`, `identity_vertex`, `repeat_injective` |
| [SubdivisionValue](Framework/SubdivisionValue.lean) | `identified`, `divided` |
| [Summands](Framework/Summands.lean) | `generalized_inverse`, `Arrow.comp`, `Arrow.split`, `Split.swap`, `Split.idem`, `Split.rest_law`, `Split.rest_one`, `Split.rest_trace` |
| [Support](Framework/Support.lean) | `detect`, `necessary`, `Projectors.nonzero`, `Projectors.word`, `supported`, `Projectors.membership`, `Projectors.support` |
| [Switch](Framework/Switch.lean) | `act_apply`, `act_zero`, `act_bits`, `port_map`, `port_mul`, `port_act`, `term_exists`, `symmetry`, `sep_of_replace` |
| [Symmetric](Framework/Symmetric.lean) | `quadratic`, `unit_symmetric`, `symmetric` |
| [Synchronized](Framework/Synchronized.lean) | `synchronized`, `degree`, `onto`, `label`, `evaluate` |
| [Synchronous](Framework/Synchronous.lean) | `whole`, `synchronous` |
| [SystemBinary](Framework/SystemBinary.lean) | `multiplication`, `reversible`, `saturated`, `level_zero`, `table_eq` |
| [Systems](Framework/Systems.lean) | `subset`, `minimal`, `through_le`, `below`, `through_mono`, `recover`, `section_le` |
| [TaggedNetwork](Framework/TaggedNetwork.lean) | `expand`, `present`, `primary` |
| [TensorRepetition](Framework/TensorRepetition.lean) | `opposite`, `unsupported`, `padding`, `forward`, `backward`, `positive`, `square` |
| [Tests](Framework/Tests.lean) | `Term.mem`, `ideal_eq_span`, `ideal_mul`, `ideal_transpose`, `ideal_stable`, `Equivalent.gram`, `Equivalent.closed` |
| [Tiles](Framework/Tiles.lean) | `scale`, `rename`, `restrict`, `times`, `unchanged` |
| [Torsion](Framework/Torsion.lean) | `period_one`, `Period.pow`, `Period.eq_one`, `root_pow_one`, `uniform_root`, `uniform_period`, `finite_traces`, `separating`, `finite` |
| [Trace](Framework/Trace.lean) | `nilpotent_of_traces`, `idempotent_of_trace_zero`, `trace_sample`, `pow_mem`, `radical_nilpotent`, `radical_trace_zero`, `trace_eq_of_equiv`, `Branching.mul`, `Branching.radical_left`, `Branching.radical_right`, `trace_of_jacobson`, `radical_iff_jacobson` |
| [TraceCuts](Framework/TraceCuts.lean) | `Sep.close`, `Sep.restore`, `card_ne`, `trace_cut`, `reduce_cut`, `lift_cut` |
| [TraceReadout](Framework/TraceReadout.lean) | `closed`, `detects` |
| [Transfer](Framework/Transfer.lean) | `endpoint`, `as_bonds`, `distribute`, `transfer`, `holographic`, `restrict`, `uniform_restriction` |
| [TransportForms](Framework/TransportForms.lean) | `outer`, `inner`, `compose`, `undo`, `Central.normalizes`, `Normalizes.mul`, `pull_comp`, `gram_mul`, `equal_gram` |
| [TransportMetric](Framework/TransportMetric.lean) | `forms`, `transport`, `adjoint`, `inverse_adjoint` |
| [TransportSlide](Framework/TransportSlide.lean) | `at_port`, `slides`, `reverse_matrix`, `dimensions`, `power_ranks` |
| [TransposeClassification](Framework/TransposeClassification.lean) | `classify`, `witness`, `normal_form`, `list`, `finite` |
| [Transverse](Framework/Transverse.lean) | `flip_flip`, `hermitian`, `flip_paste`, `mirrored`, `together`, `followed`, `transverse` |
| [Truncation](Framework/Truncation.lean) | `monotone_level`, `monotone_system`, `earlier`, `later`, `compose`, `union`, `fixed_of_small`, `determined`, `retract` |
| [Twin](Framework/Twin.lean) | `synchronized`, `sharp_eval`, `sharp_scale`, `sharp_mul` |
| [TwinLanguage](Framework/TwinLanguage.lean) | `algebraic`, `regrade_eval`, `deg`, `retrace`, `label_eq`, `duplicate_eval`, `bend_eq`, `ordinary_eq` |
| [TwistedTable](Framework/TwistedTable.lean) | `similarity`, `ortho`, `one`, `binary`, `preserves` |
| [TwoChoices](Framework/TwoChoices.lean) | `ne`, `away`, `opposite`, `cost_equal`, `at_most`, `charged`, `bound`, `sharp`, `balance` |
| [TwoClass](Framework/TwoClass.lean) | `Normal.transpose`, `Hyperbolic.transpose`, `exclusive`, `classify` |
| [TwoColorings](Framework/TwoColorings.lean) | `same_edge`, `parallel`, `count`, `zero`, `bound` |
| [TwoHalves](Framework/TwoHalves.lean) | `complementary`, `distribute`, `orientation` |
| [TwoPeaks](Framework/TwoPeaks.lean) | `mode_nz`, `Ortho.inv`, `two_peaks` |
| [UniformDiagrams](Framework/UniformDiagrams.lean) | `original`, `regular`, `menu`, `layer_eq`, `identities` |
| [UniformEquations](Framework/UniformEquations.lean) | `check_regular`, `uniform`, `relatively_open`, `counterexamples` |
| [Unipotent](Framework/Unipotent.lean) | `term_degree`, `degree`, `top`, `value`, `power_expansion`, `evaluate`, `extract` |
| [Unmarked](Framework/Unmarked.lean) | `pure_pairs`, `light_factor`, `broad`, `unmarked`, `single_mark`, `no_mark`, `small`, `plain` |
| [Unpacking](Framework/Unpacking.lean) | `backward` |
| [UnpackValue](Framework/UnpackValue.lean) | `incompatible`, `evaluation`, `bound`, `reduce` |
| [VariableFamily](Framework/VariableFamily.lean) | `gather_size`, `gather_eval` |
| [Visible](Framework/Visible.lean) | `exists_representative`, `Represents.equiv`, `Represents.unique_trace`, `Represents.left`, `Represents.right`, `Represents.mul`, `Represents.transpose`, `exists_symmetric_representative` |
| [WeightedWitness](Framework/WeightedWitness.lean) | `dot_pos`, `dot_symm`, `gap`, `overlap_eq`, `norm_eq`, `fails` |
| [Weyl](Framework/Weyl.lean) | `trace_character`, `character`, `nonzero`, `conjugate`, `identity`, `product`, `transpose`, `trace_rule`, `cap`, `inverse`, `unitary` |
| [WeylBundles](Framework/WeylBundles.lean) | `ordered`, `bundle` |
| [WeylCode](Framework/WeylCode.lean) | `fixed`, `zeroth`, `translation`, `two_letters`, `code_test` |
| [WeylLetters](Framework/WeylLetters.lean) | `gram`, `scale`, `dual`, `swap_factor`, `sharp_entry`, `eigen` |
| [WeylTest](Framework/WeylTest.lean) | `diagonal_span`, `supply`, `test`, `recognition`, `witness` |
| [WiredBundles](Framework/WiredBundles.lean) | `ordinary`, `actual`, `flat_product` |
| [WirePermutations](Framework/WirePermutations.lean) | `product`, `identity`, `right`, `unit`, `scale` |
| [WordBox](Framework/WordBox.lean) | `separate`, `read`, `supported`, `prescribed` |
| [WordCone](Framework/WordCone.lean) | `member`, `criterion`, `cap`, `batch` |
| [WordDecoder](Framework/WordDecoder.lean) | `base` |
| [WordErasure](Framework/WordErasure.lean) | `color`, `forced`, `injection`, `image` |
| [WordExpansion](Framework/WordExpansion.lean) | `pin_product`, `grouped`, `entry_sum`, `summands` |
| [WordMenu](Framework/WordMenu.lean) | `small_boxes`, `bounded_boxes`, `width`, `supplies`, `models`, `composition` |
| [WordQueries](Framework/WordQueries.lean) | `word_sample`, `bounded` |
| [WordRouting](Framework/WordRouting.lean) | `forced`, `unique`, `through`, `letter` |
| [WordWeights](Framework/WordWeights.lean) | `arrange`, `unpack`, `algebraic`, `real` |
| [Wreath](Framework/Wreath.lean) | `recover`, `wreath`, `reversal` |
| [WreathEmbedding](Framework/WreathEmbedding.lean) | `lift`, `classes`, `embedding` |
| [XiaProjection](Framework/XiaProjection.lean) | `central_signs`, `quotient_equality`, `representative`, `reflects`, `least` |
| [ZeroExtension](Framework/ZeroExtension.lean) | `isometry`, `extend`, `inside`, `outside` |
| [ZeroLabels](Framework/ZeroLabels.lean) | `valid`, `bounded`, `real`, `degree`, `same`, `excluded`, `forward`, `backward` |
