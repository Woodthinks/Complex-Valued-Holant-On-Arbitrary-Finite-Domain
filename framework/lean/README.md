# Lean proofs for the Holant classification framework

Yuxuan Zhou, *A Classification Framework for Complex-Valued Holant Problems on Arbitrary Finite Fields*.

Start with [the paper-to-code map](STATUS.md). [Framework.lean](Framework.lean) imports the proof modules, [Audit.lean](Audit.lean) checks their dependencies, and [AUDIT.txt](AUDIT.txt) records the results of an isolated build and kernel replay. [INDEX.md](INDEX.md) links to the individual files and lists the public theorem names.

The alphabet is a finite set of ordered algebraic complex tensors. The state type can be any nonempty finite type. Finite-field operations only enter results that use the extra structure on the states. Complex weights are evaluated in characteristic zero. The code formalizes selected mathematical results of the framework. The complexity dichotomy is developed separately in the companion project.

## Reading the code

```lean
import Framework
open Holant.Framework

#check partition
#check column_readout
#check Caps.ordinary_unary
#check SignLayer.no_unary
#check SignLayer.evaluate
#check FreeLoops.normalize
#check OddLift.presentation
#check OddLift.route
#check Substitution.linear
#check Packing.universal
#check Packing.ternaries
#check Cyclic.forward
#check Cyclic.cyclic
#check Powers.square
#check Observed.universal
#check Observed.Model.equivalence
#check Observed.Model.attained
#check Visible.projective_faith
#check Bundles.embedding
#check BundledEdges.reduce
#check BundledEdges.backward
#check Incidence.propagate
#check BundledEdges.equivalence
#check Systems.reconstruct_eq
#check Systems.binaryIso
#check Systems.no_largest
#check Lifts.quotient
#check Lifts.compare
#check Copies.reduce
#check Uniform.layer_eq
#check Query.bounded
#check Systems.invariant
#check Paths.Menu.prescribe
#check Examples.sixteen
#check Examples.same_table
#check Examples.mixed
#check Signs.hidden
#check Late.complete
#check CapBasis.return_test
#check Cut.infinite_iff_small
#check Visible.minimum
#check Rectangular.compression
#check PortSpan.terminal
#check DirectSum.synchronous
#check DirectSum.scalars
#check Sliding.jordan
#check Sliding.descent
#check Sliding.abelian
#check Sliding.singular
#check Reached.quotient
#check AlgebraicPoint.split
#check DescentTree.finite
#check Rows.finite_descent
#check CapBasis.GroupLaw.regular
#check Realification.component_code
#check Euclidean.Terminal.trace_formula
#check Ports.real_arity
```

These names specify the hypotheses in Lean. For instance, `partition` proves uniqueness for actual gadgets. The trace minimum specifies the family of tests on which two models must agree. The finite descent theorem assumes nondegeneracy of the trace pairing on the original binary span. These hypotheses matter when applying the results to a new model.

## Build and verify

Use the directory containing this file. The toolchain file and Lake manifest pin Lean 4.34.1 and Mathlib. Install the Lean toolchain and Python 3.10 or later, then run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

To rebuild all local modules from source in a temporary directory, audit them and replay their declarations in the Lean kernel, run

```sh
python verify.py --kernel-replay
```

The script uses the pinned dependency builds under `.lake/packages`. To use a prepared dependency cache and a specific Lean binary, pass `--packages PATH` and `--lean PATH`. The optional `--objects PATH` uses existing project objects for the audit and replay. It skips compilation. The command `python verify.py --check-files` checks the source inventory without invoking Lean.

The audit allows `propext`, `Classical.choice` and `Quot.sound`. It checks all imported project declarations, including generated declarations. The separate replay starts from external imports, rejects project axioms and submits each module's safe, total declarations in dependency order. The two counts have different scopes. The number of declarations includes generated auxiliaries and differs from the number of mathematical results.

## Reading the structural results

[Generation.lean](Framework/Generation.lean) identifies the abstract closure axioms with the finite wiring model. [Projection.lean](Framework/Projection.lean) exhibits the least lift of a binary table, and [NoLargest.lean](Framework/NoLargest.lean) gives two incompatible lifts of the scalar table. Their mixed three-edge contraction has an explicit invertible nonscalar value.

[PrescribedMonoid.lean](Framework/PrescribedMonoid.lean) starts with any finite menu of algebraic matrices, including singular matrices. It builds two languages in column Q with the same binary image on a product of state sets. One passes the directed criterion and the other fails it. In [LateOrbit.lean](Framework/LateOrbit.lean) two passing languages have identical lower tables and the first failure of pairing can be set to any prescribed even arity at least four.

[WordQueries.lean](Framework/WordQueries.lean) gives a simultaneous query formula with an explicit size bound. [PersistentCells.lean](Framework/PersistentCells.lean) proves that enlarging a language within its completed system preserves the row, column and first exceptional arity. [PersistentRows.lean](Framework/PersistentRows.lean) also handles the row and invertible cone at every cut width.

## Domain reduction

[SlidingInduction.lean](Framework/SlidingInduction.lean) constructs a compression from any nonzero symmetric sliding nilpotent. Its proof builds Jordan bases by lifting from the image. [SplitAlgorithm.lean](Framework/SplitAlgorithm.lean) handles a singular nonzero slider. A nonzero stable rank gives two strictly smaller state spaces with a common query list. [ReachedReduction.lean](Framework/ReachedReduction.lean) proves the quotient identity by expanding the edges and balancing charges. On branching components, these reductions keep the vertex labels and wiring. Pure binary cycles are a separate case. [FiniteReduction.lean](Framework/FiniteReduction.lean) iterates the two reductions to give a tree of depth at most d for positive even alphabets. Each leaf has full reach and scalar sliding algebra. [AlgebraicSplit.lean](Framework/AlgebraicSplit.lean) gives one specialization to algebraic complex numbers for both children and the recovery coefficients, preserving all the required graph identities at once.

## The four-state examples and the companion theorem

In [Sixteen.lean](Framework/Sixteen.lean), the first bit controls the binary row. The second bit controls the high-arity obstruction. Fix a row and choose any of the four columns. The code constructs an algebraic language, proves the two coordinates of its classification, and checks the directed criterion. A fifth menu fails the criterion in column Q. [SameTable.lean](Framework/SameTable.lean) compares every nonzero ordinary binary direction, including singular directions, in both directions.

[Companion.lean](Compatibility/Companion.lean) applies the existing theorem `Holant.full_dichotomy` through its public corollaries. The theorems `one_label`, `prescribed`, `prescribed_arity` and `all_sixteen` in the namespace `Holant.Framework.Companion` give the unconditional complexity conclusions for Theorems 3.13–3.15 and Proposition 3.17. The companion build is optional. It requires the two compiled projects and the CountingLib source revision pinned by the companion. Run from this folder after building both default libraries.

```sh
python Compatibility/companion.py ../../dichotomy/lean --countinglib /path/to/countinglib.zip
```

The check uses only the LP part of CountingLib and the companion files needed to build `Full.lean`. It builds those dependencies in a temporary directory. Use `--check-files` for source validation only, or replace `--countinglib` with one or more `--lp-objects PATH` arguments to reuse a prebuilt matching LP tree. The optional client checks its own transitive axioms. It is separate from the standalone replay.

## Shared files

[Holant/](Holant/) contains the exact dependency closure imported from the companion Dichotomy code. [Compatibility/Replay.lean](Compatibility/Replay.lean) is the same verifier. [DICHOTOMY.sha256](DICHOTOMY.sha256) records SHA-256 digests with line endings normalized to LF. To compare these files with an adjacent checkout, use

```sh
python verify.py --check-files --compare ../../dichotomy/lean
```

The package builds independently of the companion checkout. The original notices and license for the shared code are in [NOTICE](NOTICE) and [LICENSE](LICENSE). The accompanying paper is separate from the software.
