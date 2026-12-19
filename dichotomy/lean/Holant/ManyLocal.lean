import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Defs

/-! The two signs at a wire act by a matrix and its inverse transpose. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many.Local

variable {W C D K : Type} {I : W → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype D] [DecidableEq D] [Field K]

def act (pin : (Σ v, I v) ≃ C × Bool) (g : C → (Matrix D D K)ˣ)
    (entry : ∀ v, (I v → D) → K) (v : W) (r : I v → D) :=
  ∑ z : I v → D, (∏ i, let a := pin ⟨v,i⟩; if a.2 then (g a.1).inv (z i) (r i)
                           else (g a.1).val (r i) (z i)) * entry v z

end Holant.Many.Local
