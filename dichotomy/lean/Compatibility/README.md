# Lean interoperability with CountingLib

Three clients import [CountingLib at ca1db2cb](https://github.com/liuchliuch/countinglib/tree/ca1db2cbcb3119cdfe7f50ff5aa7cc073cb34680) by Chenghua Liu and contributors. Each upstream file stays in its original project. The lock files record the commit and SHA-256 digests of the transitive sources used by these clients. The theorem names below are local adapters.

* `CountingLib.lean` interprets an ordered Holant wiring as an open CountingLib instance with one variable per internal edge. `Holant.CountingLib.compile_diagrams` applies `Counting.Gadget.Composition` to substitute diagrams. `cover_table` relates the presentation of an expanded cover to the original cover value. `compile_size` gives the exact occurrence count.
* `Maltsev.lean` takes the output of `ComplexCSP.Structure.MaltsevCSPWitness` into the local many-sorted witness representation. `Holant.Compatibility.Maltsev.compile_correct` and `queries_correct` use the upstream construction for explicit finite constraints on a common domain with a specified preserving Maltsev operation. The local pinning algorithm handles the subsequent queries.

* `LinearProgramming/` instantiates `Holant.Oracle.LP.Solver` with the verified support-point algorithm from `Holant.Proofs.LinearProgramming.RawSource`. `Simulate` translates the cost model. `Bytes`, `Encoding` and `Implementation` relate the signed input, rational output and index encodings. `Solver` proves the interface and `Flag` uses it to compute closed orbit representatives over varying finite fields. `Closed` applies the verified modular reconstruction to any evaluator for these representatives. Its theorem live_to_exact additionally removes the zero branch under the whole-graph criterion. The LP client checks its own 324-file lock. It prefixes upstream import paths in its temporary build to disambiguate two separate files named `Holant.Network`. Declaration names and proof bodies stay unchanged.

[Full.lean](LinearProgramming/Full.lean) applies the concrete solver to the bounded-arity residue evaluator and supplies the full computational dichotomy. Its structural theorem includes tractability outside column Q and least hard witnesses for both the four-port and the connected-base tests. [Audit.lean](LinearProgramming/Audit.lean) checks these statements with the machine-level conclusions expanded.

## Reproduction

Use the toolchain and mathlib revision of the parent project. Build the local library with `lake build`. Obtain the [locked archive](https://github.com/liuchliuch/countinglib/archive/ca1db2cbcb3119cdfe7f50ff5aa7cc073cb34680.zip) or a checkout of the same revision. Run the following from the Lean project root.

```sh
python Compatibility/check.py /path/to/countinglib.zip --client all
```

The path can also be an extracted repository root. The default `--client basic` checks the first two adapters and their 17 upstream modules. Use `--client LP` to check the solver and conditional applications. The option `--client full` also checks [the final application](LinearProgramming/Full.lean) and [its axiom audit](LinearProgramming/Audit.lean). The other choices are `CountingLib`, `Maltsev` and `all`. The script verifies the digests, resolves the modules in a temporary import path, compiles local adapters with warnings treated as errors and prints axiom dependencies. Pass `--check-files` for digest and ordering checks only. The options `--lean` and `--packages` select an installed Lean executable and a Lake package directory.

With `--client full` or `--client all`, add `--kernel-replay core` to validate the transitive imports of the concrete theorem in a fresh kernel. The `all` replay scope covers the whole local library and LP clients. Use `--kernel-replay both` for the two independent passes. The [planner](kernel_replay.py) derives the import order from the sources, including the qualified LP imports. The [driver](Replay.lean) rejects unexpected axioms and replays the proof declarations before the temporary compilation directory is released.

The compatibility directory contains the adapters, verification scripts and source manifests. The main Lean library checks independently against mathlib. The LP client discharges the solver parameter of its generic algorithms. The clients for substitution and Maltsev witnesses prove compatibility results with the external APIs. The [upstream project](https://github.com/liuchliuch/countinglib) documents the licensing of its individual components.
