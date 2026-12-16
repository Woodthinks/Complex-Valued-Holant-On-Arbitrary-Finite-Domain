import Holant.PlacementSupply

/-! Aligning the physical port order with the two-wire counting program. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed.Placement
open Bundle Rank Oracle Channel Matrix
variable {C D X : Type}

def splitSlots {A : Type} (p : A → Bool) (u : Bool) :
    {i : A ⊕ A // Sum.elim p p i = u} ≃ Bool × {i : A // p i = u} where
  toFun
    | ⟨.inl i,h⟩ => (false,⟨i,h⟩)
    | ⟨.inr i,h⟩ => (true,⟨i,h⟩)
  invFun
    | (false,⟨i,h⟩) => ⟨.inl i,h⟩
    | (true,⟨i,h⟩) => ⟨.inr i,h⟩
  left_inv := by rintro ⟨_|_,_⟩ <;> rfl
  right_inv := by rintro ⟨_|_,⟨_,_⟩⟩ <;> rfl

variable (P : Placement C D X)

def doubleSlots : Match (P.pair P).ports P.ports.double :=
  fun k => splitSlots (P.sign k.1) k.2

theorem double_compatible (x : State P.ports.double D) :
    (P.pair P).coordinates (pull P.doubleSlots x) = doubleBasis P.ports P.coordinates x :=
  rfl

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
variable {ε : Bool} {ok : Answer → Prop}

theorem double_supply {U : Set (Op (X × X))}
    (h : Offers ε ok (P.pair P).coordinates.symm U) :
    FiniteSupply ε ok (expand P.ports P.coordinates '' U) := by
  apply (FiniteSupply.relabel h P.doubleSlots P.doubleSlots).restrict
  rintro _ ⟨M,hm,rfl⟩
  exact ⟨_,⟨M,hm,rfl⟩,rfl⟩

end Holant.Cook.Directed.Placement
