import Holant.ResidueRegisteredMask
import Holant.MachineFuseSpots

/-! A marked point with a physically realized subfamily of its reachable labels. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Sites.Profile
open Matrix Channel Cook.Directed Conditional Slot Slot.Hilbert UniformCenter History
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {B : (Σ v, I v) → Type} [∀ p, Fintype (B p)] [∀ p, Nonempty (B p)]
  {N : Sites S I B} {p : Σ v, I v}
def Reached (U : N.Profile p) (f : U.Point → Prop) (x : U.Point) : Prop :=
  ∃ m : U.J → Prop, m x.1 ∧ (∀ j,m j → f ⟨j,x.2⟩) ∧ U.Realizes x.2 m

end Holant.Pauli.Sites.Profile
