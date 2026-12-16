import Holant.ChannelClassical

/-!
# Orthogonal sectors of a positive graph interaction

The edge acts by a scalar on each pair of sectors. Traversing a closed
vertex wire keeps the sector fixed and contributes the sector dimension.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Mixing

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I]

structure DiagonalGraph [Fintype X] [DecidableEq X] (P : I → Op X) (W : Matrix I I ℝ) : Prop where
  hermitian : ∀ i, (P i)ᴴ = P i
  idem : ∀ i, P i * P i = P i
  orth : ∀ i j, i ≠ j → P i * P j = 0
  nonzero : ∀ i, P i ≠ 0
  total : ∑ i, P i = 1
  positive : ∀ i j, 0 < W i j
  strict : StrictClassical W

def graphArray (P : I → Op X) (W : Matrix I I ℝ) :=
  ∑ i, ∑ j, (W i j : ℂ) • (P i ⊗ₖ P j)

end Holant.Channel.Mixing