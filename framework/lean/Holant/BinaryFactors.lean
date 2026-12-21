import Holant.Criterion
import Holant.Structure

/-! Products of factors supported on disjoint sets of at most two
positions. Empty factors store scalars produced by closed components. -/
set_option autoImplicit false
noncomputable section

namespace Holant.BinaryFactors
open scoped Classical

variable {A J D : Type} [Fintype A]

def Short (p : A → J) : Prop := ∀ j, Fintype.card {a : A // p a = j} ≤ 2

def Local (p : A → J) (g : J → (A → D) → ℂ) : Prop :=
  ∀ j x y, (∀ a, p a = j → x a = y a) → g j x = g j y

def Factored (f : (A → D) → ℂ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (p : A → J) (g : J → (A → D) → ℂ),
    Short p ∧ Local p g ∧ ∀ x, f x = ∏ j, g j x

def ordered (T : Four D) : Structure.Tensor D 4 :=
  fun x => T (x ∘ Directed.order.symm)

end Holant.BinaryFactors
