import Holant.ClassicalUniformCenterLines

/-! The second four-line weave sends the outer product of a matrix to
the outer product of its network reshuffling. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel

variable {X : Type} [Fintype X] [DecidableEq X]

omit [Fintype X] [DecidableEq X] in
theorem lineWeave_outer_network (S : Op (X × X)) :
    lineWeave (Channel.outer S) = Channel.outer (Channel.network S) := by
  ext ⟨⟨a,b⟩,⟨c,d⟩⟩ ⟨⟨e,f⟩,⟨g,h⟩⟩
  rfl

end Holant.Pauli.UniformCenter
