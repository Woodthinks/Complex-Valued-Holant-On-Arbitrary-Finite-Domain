# Lean proof of the #P-hardness direction

This project formalizes the hardness implication for the directed two-loop test on a finite, nonempty domain. It accompanies the [dichotomy paper](../dichotomy.pdf), especially the four-port formulation in Theorem 1.5. Each alphabet is a finite list of ordered signatures of arbitrary arities with complex algebraic entries.

**Release scope.** Only the #P-hardness direction is complete. The token budget for this release was spent on that direction. The implication `Directed.Passes F → Easy F` remains open in this formalization. The equivalence between all criteria in the paper and their uniform decidability are outside this release.

## Main results

Import `Holant` to use the following theorems from [HardAlternative.lean](Holant/HardAlternative.lean).

| Theorem | Statement |
| --- | --- |
| `Holant.hard_on_covers` | For any four-port gadget `G` failing the directed base test, evaluation restricted to covers of that same gadget is #P-hard. |
| `Holant.hard_alternative` | If `F` fails the test, exact evaluation is #P-hard and a single failing gadget witnesses hardness on its covers. |
| `Holant.full_iff_easy` | The remaining implication for every passing alphabet is equivalent to the proposition `FullDichotomy`. |

For the local statement, fix the gadget before the input to the reduction is given. A cover is specified by its sheet count and two permutations, one for each loop. [Covers.lean](Holant/Covers.lean) constructs the resulting instance. [Oracle.lean](Holant/Oracle.lean) defines counting verifiers and polynomial-time Turing reductions on bit strings, including the cost of oracle answers. [Encoding.lean](Holant/Encoding.lean) specifies the input and exact rational-coordinate encodings.

## Checking the proof

Install Lean via [elan](https://github.com/leanprover/elan). Run these commands from `dichotomy/lean`. The toolchain file selects Lean 4.34.1 and the Lake manifest pins Mathlib and its dependencies.

```sh
lake exe cache get
lake build
lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
```

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of every declaration in the imported Holant modules, including generated declarations. It rejects new project axioms and allows only `propext`, `Classical.choice`, and `Quot.sound`. It also prints the types and axiom dependencies of the three results above. The release audit covered 380 modules including the entry point, with 8,334 declarations.

For a fresh build of all project sources in a temporary directory, run `python verify.py -j 2` after installing the dependencies and obtaining the Mathlib cache. The script requires Python 3.10 or newer. It checks the import graph, treats warnings as errors and runs the audit. Use `-j 1` on machines with limited memory.

## Reading the proof

1. [Network](Holant/Network.lean), [Criterion](Holant/Criterion.lean) and [Dichotomy](Holant/Dichotomy.lean) define the counting problem, the directed test and the hardness predicates.
2. [AlgebraicMinimum](Holant/AlgebraicMinimum.lean) selects an algebraic balanced representative. [SpecializationDefect](Holant/SpecializationDefect.lean) and [ChannelTestChoi](Holant/ChannelTestChoi.lean) turn a failed marginal identity into an algebraic obstruction on the original wires.
3. [GridTransfer](Holant/GridTransfer.lean), [RankRule](Holant/RankRule.lean) and [CookRank](Holant/CookRank.lean) implement interpolation and rank reduction. [PlacementChannel](Holant/PlacementChannel.lean) transfers hardness to the fixed cover oracle. [HardAlternative](Holant/HardAlternative.lean) assembles the two hardness results.
