import Holant.ClassicalSwapCut

/-!
# Replay of physical refinements

A refinement reads a single local tensor and the previously found
projections at its incidences. The predicates below separate ordinary
algebraic operations on these data from the two spectral operations
used in a scan. For the latter we record the exact nonzero scalars
required to remain units at a residue place.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Replay

open Conditional Center MatchedSpace

variable {C D X Y : Type} [Fintype X] [Fintype Y]

def regular [DecidableEq X] (Good : ℂ → Prop) (A : Op X) : Prop :=
  ∀ z : ℂ, z ∈ spectrum ℂ A → z ≠ 0 → Good z

def mass (M : Blocks X Y) (j : Fin M.n) : ℂ :=
  ∑ t : M.C j, (M.theta j).mass t ^ 2

def cut [DecidableEq X] (Good : ℂ → Prop) (M : Blocks X Y) : Prop :=
  regular Good (Channel.left M.rho) ∧ ∀ j, Good (mass M j)

structure System (C D : Type) where
  Good : ℂ → Prop
  Has : ∀ {X : Type}, Placement C D X → Op X → Prop
  one : ∀ {X : Type} [DecidableEq X] (P : Placement C D X), Has P 1
  pair : ∀ {X Y : Type} {P : Placement C D X} {Q : Placement C D Y}
    {A : Op X} {B : Op Y}, Has P A → Has Q B → Has (P.pair Q) (A ⊗ₖ B)
  mul : ∀ {X : Type} [Fintype X] {P : Placement C D X}
    {A B : Op X}, Has P A → Has P B → Has P (A * B)
  move : ∀ {X Y : Type} {P : Placement C D X} {Q : Placement C D Y}
    {e : X ≃ Y} {B : Op Y}, Placement.Order P Q e → Has Q B → Has P (B.submatrix e e)
  transpose : ∀ {X : Type} {P : Placement C D X} {A : Op X}, Has P A → Has P.dual Aᵀ
  left : ∀ {X Y : Type} [Fintype Y] {P : Placement C D X} {Q : Placement C D Y}
    {A : Op (X × Y)}, Has (P.pair Q) A → Has P (Channel.left A)
  sum : ∀ {X I : Type} [Fintype I] {P : Placement C D X} {A : I → Op X},
    (∀ i, Has P (A i)) → Has P (∑ i, A i)
  support : ∀ {X : Type} [Fintype X] [DecidableEq X] {P : Placement C D X}
    {A B : Op X}, A.PosSemidef → regular Good A → SupportOf A B → Has P A → Has P B
  center : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P : Placement C D X} {Q : Placement C D Y} {M : Blocks X Y},
    cut Good M → Has (P.pair Q) M.rho → ∀ j, Has P (block M j)
  exchange : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    {P : Placement C D X} {Q : Placement C D Y} {M : Blocks X Y},
    cut Good M → Has (P.pair Q) M.rho → Has (P.pair P) (exchangeGate M)

def System.all (C D : Type) : System C D where
  Good _ := True
  Has _ _ := True
  one _ := trivial
  pair _ _ := trivial
  mul _ _ := trivial
  move _ _ := trivial
  transpose _ := trivial
  left _ := trivial
  sum _ := trivial
  support _ _ _ _ := trivial
  center _ _ _ := trivial
  exchange _ _ := trivial

end Replay

end Holant.Pauli

