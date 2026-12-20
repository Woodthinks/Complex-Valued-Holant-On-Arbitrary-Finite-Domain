# Complex-valued Holant on finite domains in Lean

This project accompanies the [dichotomy paper](../dichotomy.pdf). It formalizes the directed four-port test on a finite nonempty domain with a finite alphabet of ordered signatures of arbitrary arity and complex algebraic weights.

**Scope.** The hardness implication is complete for every such domain. Both implications are proved on one-element domains. The general polynomial-time direction remains open in this formalization. The exact remaining statement is `Holant.full_iff_easy` in [HardAlternative.lean](Holant/HardAlternative.lean).

## Results

After `import Holant`, the following results are available.

| Result | Content |
| --- | --- |
| [`Holant.hard_on_covers`](Holant/HardAlternative.lean) | Each failing four-port gadget witnesses hardness on its own family of covers. |
| [`Holant.hard_alternative`](Holant/HardAlternative.lean) | An alphabet failing the directed test is #P-hard, with a single gadget witnessing the failure. |
| [`Holant.Directed.finite_gadget_tests`](Holant/BouquetPassingHull.lean) | At a fixed alphabet format, a finite list of tests suffices simultaneously for all complex tables of that format. This is an existence theorem. |
| [`Holant.Many.whole_of_directed`](Holant/BouquetPassingHull.lean) | Directed passing implies the structural condition `Many.Whole`. |
| [`Holant.one_state_dichotomy`](Holant/MachineOneState.lean) | Every algebraic alphabet on a one-element domain satisfies `DichotomyFor`, including alphabets with nullary signatures. |
| [`Holant.full_iff_easy`](Holant/HardAlternative.lean) | `FullDichotomy` is equivalent to proving `Directed.Passes F → Easy F` for every alphabet in scope. |

For the local statement, fix the gadget before the input to the reduction is given. A cover is specified by its sheet count and two permutations, one for each loop. [Covers.lean](Holant/Covers.lean) constructs the resulting instance. [Oracle.lean](Holant/Oracle.lean) defines counting verifiers and polynomial-time Turing reductions on bit strings, including the cost of oracle answers. [Encoding.lean](Holant/Encoding.lean) specifies the input and exact rational-coordinate encodings.

## Polynomial-time direction

[MachineLivePortProduct](Holant/MachineLivePortProduct.lean) separates the port-product case of a live input. [MachineJointConditions](Holant/MachineJointConditions.lean) gives sufficient conditions for registered support and pure-cycle tests to certify a common table. [MachineTerminalJointProduction](Holant/MachineTerminalJointProduction.lean) constructs one block family for the contraction and both tests, given the local comparisons, naming and access hypotheses. [ResidueTerminalSum](Holant/ResidueTerminalSum.lean) reconstructs the total from the sector values. The remaining task is to construct and evaluate these data uniformly from every passing input within the polynomial time bound. The declaration [`FullDichotomy`](Holant/Dichotomy.lean) specifies the goal.

## Checking the proof

Install Lean via [elan](https://github.com/leanprover/elan). Run these commands from `dichotomy/lean`. The toolchain file selects Lean 4.34.1 and the Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of every declaration in the imported Holant modules, including generated declarations. It rejects new project axioms and allows only `propext`, `Classical.choice`, and `Quot.sound`. The [audit output](AUDIT.txt) records an incremental check of this release, including its entry point.

For a fresh build of all project sources in a temporary directory, run `python verify.py -j 2` after installing the dependencies and obtaining the Mathlib cache. The script requires Python 3.10 or newer. It checks the import graph, treats warnings as errors and runs the audit. Use `-j 1` on machines with limited memory.

## Reading the hardness proof

1. [Network](Holant/Network.lean), [Criterion](Holant/Criterion.lean) and [Dichotomy](Holant/Dichotomy.lean) define the counting problem, the directed test and the hardness predicates.
2. [AlgebraicMinimum](Holant/AlgebraicMinimum.lean) selects an algebraic balanced representative. [SpecializationDefect](Holant/SpecializationDefect.lean) and [ChannelTestChoi](Holant/ChannelTestChoi.lean) turn a failed marginal identity into an algebraic obstruction on the original wires.
3. [GridTransfer](Holant/GridTransfer.lean), [RankRule](Holant/RankRule.lean) and [CookRank](Holant/CookRank.lean) implement interpolation and rank reduction. [PlacementChannel](Holant/PlacementChannel.lean) transfers hardness to the fixed cover oracle. [HardAlternative](Holant/HardAlternative.lean) assembles the two hardness results.

## Citation and license

If you use this formalization, please cite Yuxuan Zhou's [*A Dichotomy for Complex-Valued Holant Problems on Every Finite Domain*](../dichotomy.pdf) (2026). See [CITATION.cff](../../CITATION.cff) for citation metadata.

The original Lean code, verification scripts, and documentation in this directory are licensed under the [Apache License 2.0](../../LICENSE). The manuscripts are excluded. See [NOTICE](../../NOTICE) for details.
