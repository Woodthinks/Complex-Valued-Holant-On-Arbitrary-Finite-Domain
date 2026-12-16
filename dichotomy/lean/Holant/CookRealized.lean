import Holant.CookBlockSupply

/-! A fixed block may use any finite collection of sites and internal wires. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] {A : Bundle C}

def realized (B : Bundle C) (S : Set (Gate A D)) : Set (Gate B D) :=
  {M | ∃ (W : Type) (_ : Fintype W) (E : Bundle C), M ∈ blocks B E W S}

end Holant.Cook.Directed
