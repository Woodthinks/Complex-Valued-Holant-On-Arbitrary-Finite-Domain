# Formal developments for Complex-Valued Holant on Arbitrary Finite Domains

This Lean 4 project studies ordered Holant signatures of arbitrary arity with algebraic complex entries. The edge state type is any nonempty finite set. A finite field and a presentation of a finite extension by a polynomial quotient both supply such a type. Residue fields used by the reconstruction algorithm have a different role.

**The main theorem is [Holant.full_dichotomy](Compatibility/LinearProgramming/Full.lean).** For every fixed finite alphabet on a nonempty finite set of states, passing the directed four-port test gives polynomial-time exact evaluation. Failure gives #P-hardness under polynomial-time Turing reductions, already on covers of one fixed connected base. All arities are allowed.

[StructuralDichotomy](Holant/DichotomyClassification.lean) places every language in a unique cell of a four-by-four partition. All twelve cells in columns P, T and H are tractable. A failure in Q has an indecomposable four-port witness. The [classification machine](Holant/RecognitionJoint.lean) computes the column and the complexity branch at fixed format. On failure it indexes a smallest four-port obstruction and a smallest connected obstruction in two fixed lists. The two sizes are minimized separately.

The [proof inventory](STATUS.md) links the mathematical statements to the code. The [audit record](AUDIT_TERMINAL.txt) gives kernel replay counts and the axiom dependencies of the public theorems.

## Theorem guide

| Entry in [Full.lean](Compatibility/LinearProgramming/Full.lean) | Formal conclusion |
|---|---|
| `full_dichotomy`, `finite_domain_dichotomy` | The [two implications](Holant/Dichotomy.lean) for an arbitrary finite domain or a specified alphabet. |
| `evaluation_dichotomy` | The disjunction with a fixed hard cover restriction on failure. |
| `matched_dichotomy`, `connected_dichotomy` | The normalized positive criterion on whole-base representatives. One connected witness suffices. |
| `structural_dichotomy` | The sixteen structural cells and the least witnesses in the hard branch. |
| `uniform_residue_evaluation` | One program and one time polynomial for each state space and arity bound, over all sufficiently large residue characteristics and [admissible local tables](Holant/UniformLift.lean). |
| `finite_format_dichotomy`, `recognition_dichotomy`, `classification_machine` | Finite connected tests and polynomial-time decisions for the [common-field input format](Holant/RecognitionInput.lean). |

The general evaluator acts on a graph with fixed signature tables. In the recognition results the domain and indexed arities are fixed, while the entries, their common number field and its degree may vary. The [finite tests over arbitrary complex entries](Holant/ConnectedEquationFinite.lean) are algebraic statements. Exact computation uses algebraic complex weights.

## Citation and license

If you use this Lean formalization, please cite the accompanying paper.

> Yuxuan Zhou. *A Dichotomy for Complex-Valued Holant Problems on Every Finite Domain*. Manuscript, 2026.

[CITATION.cff](CITATION.cff) provides the citation metadata for GitHub.

The original Lean code, verification scripts, and repository documentation are licensed under the [Apache License 2.0](LICENSE). Yuxuan Zhou retains copyright in the manuscript, which is excluded from the software license. See [NOTICE](NOTICE) for attribution and the scope of the license.

## Reading order

1. [Network](Holant/Network.lean), [Criterion](Holant/Criterion.lean) and [Oracle](Holant/Oracle.lean) define the counting problem, its test and the cost model. [Reduction](Holant/Reduction.lean) identifies the computational implications needed for both directions.
2. [CoverSeparation](Holant/CoverSeparation.lean), [AlgebraicMinimum](Holant/AlgebraicMinimum.lean) and [ShapeStar](Holant/ShapeStar.lean) connect balanced tensors, algebraic representatives and ordinary cut diagrams.
3. [GridTransfer](Holant/GridTransfer.lean), [RankRule](Holant/RankRule.lean) and [CookRank](Holant/CookRank.lean) implement interpolation and rank reduction. [PlacementHard](Holant/PlacementHard.lean) and [PlacementStrict](Holant/PlacementStrict.lean) connect two different matrix witnesses to a complete verifier reduction. [PlacementImage](Holant/PlacementImage.lean), [PlacementChannel](Holant/PlacementChannel.lean) and [ChannelTestChoi](Holant/ChannelTestChoi.lean) turn each failing test into one of these witnesses.
4. [ClassicalOrdinary](Holant/ClassicalOrdinary.lean), [ClassicalBlocksValue](Holant/ClassicalBlocksValue.lean) and [Residues](Holant/Residues.lean) handle classical supports, block sums and exact reconstruction.
5. [Whole](Holant/Whole.lean) treats a whole input graph as a base. [WholeValue](Holant/WholeValue.lean) recovers its local kets and proves equality to the original contraction, with its exact scalar. [ClassicalRestriction](Holant/ClassicalRestriction.lean) proves full marginal rank after active restriction.
6. [ChannelFlagIteration](Holant/ChannelFlagIteration.lean) bounds the number of rational refinements. [MachineGraph](Holant/MachineGraph.lean) starts the computation on the original bits. [MachineClosed](Holant/MachineClosed.lean) proves that the value at the computed closed representative is the requested modular contraction. [MachineLive](Holant/MachineLive.lean) dispatches vanishing cases before calling a nonzero evaluator. The LP algorithm in [Closed](Compatibility/LinearProgramming/Closed.lean) comes from CountingLib.
7. [TransportProjection](Holant/TransportProjection.lean) proves commutation for paths of partial isometries. [TransportWeights](Holant/TransportWeights.lean) builds separating gradings on a bounded cover under the stated transport hypotheses. [WeightSaddle](Holant/WeightSaddle.lean) and [WeightDeletion](Holant/WeightDeletion.lean) convert this adjustment into a common rational level and a positive compatible flow on precisely the surviving labels under the logarithmic marginal and conditional expectation hypotheses. [MachineSolver](Holant/MachineSolver.lean) supports the classical certificate search.
8. [DescentPlace](Holant/DescentPlace.lean) and [DescentModel](Holant/DescentModel.lean) lift a live model to a common valuation ring. [DescentInduction](Holant/DescentInduction.lean) and [DescentNormalize](Holant/DescentNormalize.lean) prove termination and orbit agreement for normalized charts.
9. [SharedEntire](Holant/SharedEntire.lean) and [SharedProjection](Holant/SharedProjection.lean) derive the local logarithm and two-site projection identities directly from physical tests. [CartanSimultaneous](Holant/CartanSimultaneous.lean) proves the compatible abelian subspace theorem, with [CartanFlow](Holant/CartanFlow.lean) providing the local reversal.
10. [TorusSites](Holant/TorusSites.lean) supplies the tilt and deletion law directly for physical sites. [PassageCover](Holant/PassageCover.lean) constructs a compatible bounded cover. [ClassicalSiteReady](Holant/ClassicalSiteReady.lean) and [ClassicalSiteValue](Holant/ClassicalSiteValue.lean) decompose the contraction by compatible sectors.
11. [ChannelFlagRecursive](Holant/ChannelFlagRecursive.lean) restarts on a smaller support. [ChannelFlagMenu](Holant/ChannelFlagMenu.lean) connects this step to the finite menus for modular descent. [MachineWeylTable](Holant/MachineWeylTable.lean) treats finite lists of matrix lines.
12. [EmpiricalPrepare](Holant/EmpiricalPrepare.lean) and [EmpiricalScale](Holant/EmpiricalScale.lean) relate local weight fits to finite spectral data and paired coordinates. [ClassicalProbeAll](Holant/ClassicalProbeAll.lean) proves completeness of the corresponding probes under the preparation hypothesis.
13. [SixMenu](Holant/SixMenu.lean) and [SixCommuting](Holant/SixCommuting.lean) give a finite list of toral directions and a common power bound for admissible matrix sets.
14. [ResidueSeedRecognition](Holant/ResidueSeedRecognition.lean) and [MachineFibreSeedCopies](Holant/MachineFibreSeedCopies.lean) recover local data and labels in common coordinates. [MachineRegisteredActualContraction](Holant/MachineRegisteredActualContraction.lean) combines the registered entries, cycle tests and scalar calculation. [ResidueTerminalAlgorithm](Holant/ResidueTerminalAlgorithm.lean) compiles the evaluation.
15. [UniformMachine](Holant/UniformMachine.lean) constructs the bounded-arity residue evaluator. [UniformTransfer](Holant/UniformTransfer.lean) applies it to exact fixed-language evaluation. [HardAlternative](Holant/HardAlternative.lean) supplies the other branch. [Full](Compatibility/LinearProgramming/Full.lean) instantiates the concrete linear programming solver.
16. [BinaryRows](Holant/BinaryRows.lean) and [BinaryColumns](Holant/BinaryColumns.lean) connect the structural partition to the four-port test. [SealCriterion](Holant/SealCriterion.lean) and [ConnectedEquationCriterion](Holant/ConnectedEquationCriterion.lean) connect this test to the normalized whole-base condition. [RecognitionJoint](Holant/RecognitionJoint.lean) returns the column and the two witness indices in a single output word.

## External results

[Compatibility](Compatibility/README.md) contains the independent clients of Chenghua Liu's [CountingLib](https://github.com/liuchliuch/countinglib). They use the upstream proofs of gadget composition, witness construction and rational linear programming through Lean imports. The local library takes an LP solver as an argument. [Full.lean](Compatibility/LinearProgramming/Full.lean) specializes that argument to the concrete CountingLib solver. The compatibility check verifies the hashes of the imported sources against a pinned revision.

## Standard build

The toolchain is Lean 4.34.1. The Lake manifest pins Mathlib and its dependencies. From this directory, with the matching toolchain available, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean AuditTerminal.lean
```

## Isolated verification

With Python 3.10 or later and the [pinned CountingLib archive](https://github.com/liuchliuch/countinglib/archive/ca1db2cbcb3119cdfe7f50ff5aa7cc073cb34680.zip), run these commands from the project root.

```sh
python verify.py --countinglib /path/to/countinglib.zip --check-files --kernel-replay both
python verify.py --countinglib /path/to/countinglib.zip --kernel-replay both -j 1
```

The first command checks the toolchain, the source and import inventory, the replay plan and the external source digests. The second rebuilds the project in isolation, runs [Audit.lean](Audit.lean) and [AuditTerminal.lean](AuditTerminal.lean), then compiles the LP clients. The [final audit](Compatibility/LinearProgramming/Audit.lean) instantiates the two computational implications and the structural theorem. It rejects transitive axiom dependencies outside `propext`, `Classical.choice` and `Quot.sound`.

The optional `--kernel-replay both` runs [Lean.Replay](Compatibility/Replay.lean) in two fresh processes. The first checks the import closure of `Compatibility.LinearProgramming.Full`. The second checks all local library modules, the LP clients and the pinned LP dependencies. Lean and Mathlib imports form the initial kernel environment. The driver rejects new axioms and follows Lean's replay treatment of partial and unsafe runtime constants. Choose `core` or `all` for a single pass.

Omitting both `--countinglib` and `--kernel-replay` checks the local library through the solver-parameterized theorem. The flags `--lean PATH_TO_LEAN` and `--packages PATH_TO_LAKE_PACKAGES` select an external toolchain and dependency cache. The packages directory contains `mathlib/.lake/build/lib/lean` along with the other Lake dependencies.

The graph and field representations are mathematical objects. Classical choices select a power basis, representatives and finite tables. The machine semantics in [Oracle.lean](Holant/Oracle.lean) account for time on binary strings, including oracle responses. An algebraic identity and a polynomial bound on the size of a field give separate proof obligations from an efficient algorithm for its contractions.
