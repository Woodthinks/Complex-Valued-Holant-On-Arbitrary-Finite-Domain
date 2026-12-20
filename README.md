# Complex-Valued Holant on Arbitrary Finite Domains

Yuxuan Zhou

| Paper | Scope |
| --- | --- |
| [A Classification Framework for Complex-Valued Holant Problems on Arbitrary Finite Fields](framework/framework.pdf) | Classifies signature sets by the binary gadgets they generate and by the first obstruction to tensor factorization. |
| [A Dichotomy for Complex-Valued Holant Problems on Every Finite Domain](dichotomy/dichotomy.pdf) | Studies exact evaluation for finite sets of ordered signatures with complex algebraic entries. The four-port criterion uses covers of a one-vertex graph with two loops. |

## Lean formalization

[Holant.full_dichotomy](dichotomy/lean/Compatibility/LinearProgramming/Full.lean) proves both directions of the dichotomy for any nonempty finite domain and any fixed finite alphabet of ordered signatures with complex algebraic entries. Passing the directed four-port test gives polynomial-time exact evaluation. A failing test gives #P-hardness under polynomial-time Turing reductions, already on covers of a fixed connected graph.

[The structural classification](dichotomy/lean/Holant/DichotomyClassification.lean) connects the proof to the framework's sixteen cells. The twelve cells in columns P, T and H are tractable. In column Q the directed test decides the branch. At fixed domain and indexed arities, the [classification algorithm](dichotomy/lean/Holant/RecognitionJoint.lean) also returns indices of smallest witnesses on failure.

The [Lean project](dichotomy/lean/README.md) gives the theorem statements and verification commands. The complete proof uses the verified linear programming solver from [CountingLib](https://github.com/liuchliuch/countinglib/tree/ca1db2cbcb3119cdfe7f50ff5aa7cc073cb34680). The [audit record](dichotomy/lean/AUDIT_TERMINAL.txt) lists the kernel replay results and the axioms of the final theorems.

## Citation and license

If you use the Lean formalization, please cite the accompanying paper.

> Yuxuan Zhou. [*A Dichotomy for Complex-Valued Holant Problems on Every Finite Domain*](dichotomy/dichotomy.pdf). Manuscript, 2026.

The [citation metadata](CITATION.cff) lists this paper as the preferred citation for the software.

The original Lean code, verification scripts, and documentation in [`dichotomy/lean/`](dichotomy/lean/) are licensed under the [Apache License 2.0](LICENSE). Both manuscripts are excluded from the software license and remain under Yuxuan Zhou's copyright. See [NOTICE](NOTICE) for details.
