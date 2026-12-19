import Holant.CartanDual

/-! Dual unitary frames and their diagonal entries. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Conditional
open Channel Matrix Change Holant.Cartan
open scoped MatrixOrder ComplexOrder Kronecker Classical
open Gauge Mixing Corners
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] (e : X ≃ Y)

omit [Fintype X] [Fintype Y] in
theorem mirror_one : mirror e (1 : Op X) = 1 := by
  ext a b
  simp [mirror, Matrix.one_apply]

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem mirror_star (M : Op X) : (mirror e M)ᴴ = mirror e Mᴴ := rfl

def dualFrame (U : Rot X) : Rot Y :=
  ⟨mirror e U.valᴴ,by
    constructor
    · change (mirror e U.valᴴ)ᴴ * _ = _
      rw [mirror_star,conjTranspose_conjTranspose,← mirror_mul,
        show U.valᴴ * U.val = 1 from U.property.1,mirror_one]
    · change _ * (mirror e U.valᴴ)ᴴ = _
      rw [mirror_star,conjTranspose_conjTranspose,← mirror_mul,unitary_right,mirror_one]⟩

theorem mirror_read (U : Rot X) (z : X → ℂ) :
    mirror e (rotateDiagonal U z) = rotateDiagonal (dualFrame e U) (z ∘ e.symm) := by
  have hm : mirror e (diagonal z) = diagonal (z ∘ e.symm) := by
    ext a b
    simp [mirror, Matrix.diagonal_apply]
  change mirror e (U.val * diagonal z * U.valᴴ) =
    mirror e U.valᴴ * diagonal _ * (mirror e U.valᴴ)ᴴ
  rw [mirror_mul,mirror_mul,hm,mirror_star,conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem mirror_real (U : Rot X) (z : X → ℝ) :
    mirror e (realRotate U z) = realRotate (dualFrame e U) (z ∘ e.symm) :=
  mirror_read e U _

end Holant.Pauli.Conditional
