import Lake
open Lake DSL

package holantFramework where
  version := v!"0.1.0"
  fixedToolchain := true
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "d13f23b723b8a846827a245b89c10fc7d3f11612"

lean_lib Holant where
  roots := #[`Holant.BinaryColumns,
    `Holant.BinaryPairing,
    `Holant.BinaryRowTransfer,
    `Holant.BinaryRows,
    `Holant.BinaryWitness,
    `Holant.BouquetScaling,
    `Holant.Criterion,
    `Holant.FiniteProducts,
    `Holant.Marginal,
    `Holant.Network,
    `Holant.Orders,
    `Holant.Regular,
    `Holant.Representative,
    `Holant.ResidueIdempotent,
    `Holant.Spectrum,
    `Holant.Structure,
    `Holant.WordMatrix,
    `Holant.Words]

@[default_target] lean_lib Framework
