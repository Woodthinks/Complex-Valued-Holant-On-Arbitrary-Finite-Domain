# Complex-Valued Holant on Arbitrary Finite Domains

Yuxuan Zhou

| Paper | Scope |
| --- | --- |
| [A Classification Framework for Complex-Valued Holant Problems on Arbitrary Finite Fields](framework/framework.pdf) | Classifies signature sets by the binary gadgets they generate and by the first obstruction to tensor factorization. |
| [A Dichotomy for Complex-Valued Holant Problems on Every Finite Domain](dichotomy/dichotomy.pdf) | Studies exact evaluation for finite sets of ordered signatures with complex algebraic entries. The four-port criterion uses covers of a one-vertex graph with two loops. |

## Lean formalization

**Only the #P-hardness direction is complete in Lean.** The available token budget limited this release to that direction. The polynomial-time algorithm for every passing alphabet and the full dichotomy remain to be formalized.

The main theorem [`Holant.hard_alternative`](dichotomy/lean/Holant/HardAlternative.lean) proves that failure of the directed test implies #P-hardness. The stronger local statement `Holant.hard_on_covers` proves hardness on the covers of **each** failing four-port gadget. Once the gadget is fixed, only the two sheet permutations vary.

The [Lean project](dichotomy/lean/README.md) contains the proof, its dependencies, and instructions for reproducing the axiom audit.
