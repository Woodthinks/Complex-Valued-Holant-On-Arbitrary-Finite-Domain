# Complex-Valued Holant on Arbitrary Finite Domains

Yuxuan Zhou

| Paper | Scope |
| --- | --- |
| [A Classification Framework for Complex-Valued Holant Problems on Arbitrary Finite Fields](framework/framework.pdf) | Classifies signature sets by the binary gadgets they generate and by the first obstruction to tensor factorization. |
| [A Dichotomy for Complex-Valued Holant Problems on Every Finite Domain](dichotomy/dichotomy.pdf) | Studies exact evaluation for finite sets of ordered signatures with complex algebraic entries. The four-port criterion uses covers of a one-vertex graph with two loops. |

## Lean formalizations

| Project | What the Lean proofs establish | Verification |
| --- | --- | --- |
| [Dichotomy](dichotomy/lean/README.md) | Both directions of the main dichotomy theorem, including the polynomial-time algorithm. | [Theorem guide](dichotomy/lean/STATUS.md) · [Kernel replay and axiom audit](dichotomy/lean/AUDIT_TERMINAL.txt) |
| [Framework](framework/lean/README.md) | Selected results from the paper. Each entry in the scope table specifies the statement proved and its hypotheses. | [Paper-to-code map](framework/lean/STATUS.md) · [Module index](framework/lean/INDEX.md) · [Audit](framework/lean/AUDIT.txt) |

### Dichotomy

[Holant.full_dichotomy](dichotomy/lean/Compatibility/LinearProgramming/Full.lean) proves both directions of the dichotomy for any nonempty finite domain and any fixed finite alphabet of ordered signatures with complex algebraic entries. Passing the directed four-port test gives polynomial-time exact evaluation. A failing test gives #P-hardness under polynomial-time Turing reductions, already on covers of a fixed connected graph.

[The structural classification](dichotomy/lean/Holant/DichotomyClassification.lean) connects the proof to the framework's sixteen cells. The twelve cells in columns P, T and H are tractable. In column Q the directed test decides the branch. At fixed domain and indexed arities, the [classification algorithm](dichotomy/lean/Holant/RecognitionJoint.lean) also returns indices of smallest witnesses on failure.

The [Dichotomy project](dichotomy/lean/README.md) gives the theorem statements and verification commands. The complete proof uses the verified linear programming solver from [CountingLib](https://github.com/liuchliuch/countinglib/tree/ca1db2cbcb3119cdfe7f50ff5aa7cc073cb34680). The [audit record](dichotomy/lean/AUDIT_TERMINAL.txt) lists the kernel replay results and the axioms of the final theorems.

### Framework

The [standalone library](framework/lean/Framework.lean) proves the structural partition, the projection to binary gadgets and examples separating the two coordinates. It also contains proofs about cut spaces, domain reduction, realification and witnesses of bounded arity. The [optional companion](framework/lean/Compatibility/Companion.lean) uses the Dichotomy theorem to prove that every cell has a tractable example and that each row has a hard example in column Q with the same binary table.

The Framework formalization is partial. For example, [the reduction tree](framework/lean/Framework/FiniteReduction.lean) has depth at most the domain size for alphabets of positive even arity. Its leaves have full reach and scalar sliding algebra. The additional conclusions about closed orbits and semisimplicity at every cut remain outside this proof. The [scope table](framework/lean/STATUS.md#boundaries) also explains which algorithmic cost bounds and results from the literature are outside the formalization.

Both projects use Lean 4.34.1. Follow the [Dichotomy verification instructions](dichotomy/lean/README.md#isolated-verification) for the full theorem and the [Framework verification instructions](framework/lean/README.md#build-and-verify) for the standalone proofs. The [cross-project check](framework/lean/README.md#the-four-state-examples-and-the-companion-theorem) is separate from the standalone Framework audit.

## Citation and license

Please cite the paper corresponding to the code you use. Citation metadata is available for [Dichotomy](dichotomy/lean/CITATION.cff) and [Framework](framework/lean/CITATION.cff).

The Lean projects include their own license and attribution files. See the [Dichotomy license](dichotomy/lean/LICENSE) and [notice](dichotomy/lean/NOTICE), and the [Framework license](framework/lean/LICENSE) and [notice](framework/lean/NOTICE). Both manuscripts remain under Yuxuan Zhou's copyright and are excluded from the software license.
