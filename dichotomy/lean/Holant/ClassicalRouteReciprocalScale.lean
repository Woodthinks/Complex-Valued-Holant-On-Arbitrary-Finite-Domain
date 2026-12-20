import Holant.ClassicalRouteFrame

/-! Reciprocal rescaling of the two directions leaves a pure route
transition unchanged. -/
set_option autoImplicit false
noncomputable section

namespace Holant.ClassicalSum.Cycle.Transition
open Matrix

variable {X K : Type} [Field K]

theorem C_reciprocal_scale (M N : Matrix X X K) (c : K) (live : c ≠ 0) :
    C (c • M) (c⁻¹ • N) = C M N := by
  ext ⟨a,b⟩ ⟨d,e⟩
  simp only [C,conjugation,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  field_simp [live]

end Holant.ClassicalSum.Cycle.Transition
