import Holant.ScalarCoverRowProduct

/-! Match the pointwise matrix product to the cover-wide table. -/
set_option autoImplicit false
set_option maxHeartbeats 220000
noncomputable section

namespace Holant.Pauli.Sites.Selection.Plan.Viewed

/-- A row product depends on its three typed arguments only.
The first and last products keep the same local pair index. -/
theorem rowProduct_transport {K R X Y : Type} [Mul K]
    (reg : R → K) (pair : X → Y → K)
    {r r' : R} {x x' : X} {y y' : Y}
    (hr : r = r') (hx : x = x') (hy : y = y') :
    reg r * pair x y = reg r' * pair x' y' :=
  congrArg₂ (fun a b : K => a * b) (congrArg reg hr) (congrArg₂ pair hx hy)

end Holant.Pauli.Sites.Selection.Plan.Viewed
