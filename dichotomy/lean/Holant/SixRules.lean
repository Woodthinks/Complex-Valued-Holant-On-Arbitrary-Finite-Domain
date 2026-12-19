import Holant.PlacementTurn
import Holant.SixPositive
import Holant.SixMarginal

/-! Operations used before taking any holomorphic closure. The matrix
coordinates may include both orientations of the same physical wire. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Cook.Directed Matrix Channel Channel.Register Channel.Mixing Interpolation
open scoped Classical MatrixOrder ComplexOrder Kronecker
variable {C D X Y Z K : Type}

structure Rules (C D : Type) where
  atPort : {X : Type} → Placement C D X → Set (Op X)
  one : ∀ {X : Type} [DecidableEq X] {P : Placement C D X}, (1 : Op X) ∈ atPort P
  mul : ∀ {X : Type} [Fintype X] {P : Placement C D X} {M N : Op X},
    M ∈ atPort P → N ∈ atPort P → M * N ∈ atPort P
  adj : ∀ {X : Type} {P : Placement C D X} {M : Op X}, M ∈ atPort P → Mᴴ ∈ atPort P
  pair : ∀ {X Y : Type} {P : Placement C D X} {Q : Placement C D Y} {M : Op X} {N : Op Y},
    M ∈ atPort P → N ∈ atPort Q → M ⊗ₖ N ∈ atPort (P.pair Q)
  trace : ∀ {X Y : Type} [Fintype Y] {P : Placement C D X} {Q : Placement C D Y}
    {M : Op (X × Y)}, M ∈ atPort (P.pair Q) → left M ∈ atPort P
  move : ∀ {X Y : Type} {P : Placement C D X} {Q : Placement C D Y} {e : X ≃ Y}
    {M : Op Y}, P.Order Q e → M ∈ atPort Q → M.submatrix e e ∈ atPort P
  reverse : ∀ {X Y : Type} {P : Placement C D X} {Q : Placement C D Y}
    {M : Op (X × Y)}, M ∈ atPort (P.pair Q) → reverseLast M ∈ atPort (P.pair Q.dual)
  turn : ∀ {X : Type} {P : Placement C D X} {M : Op (X × X)},
    M ∈ atPort (P.pair P.dual) → shuffle M ∈ atPort (P.pair P)

namespace Rules
variable (R : Rules C D)

def tests : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {P : Placement C D X} {Q : Placement C D Y}
    {M : Op (X × Y)}, M ∈ R.atPort (P.pair Q) → Channel.Passes (M * Mᴴ)

def powers : Prop :=
  ∀ {X : Type} [Fintype X] [DecidableEq X] {P : Placement C D X}
    {M : Op X} (h : M.PosSemidef), M ∈ R.atPort P → ∀ t, powerAt h t ∈ R.atPort P

def scales : Prop :=
  ∀ {X : Type} {P : Placement C D X} {M : Op X}, M ∈ R.atPort P → ∀ c : ℂ, c • M ∈ R.atPort P

def returns {ι : Type} {β : ι → Type} (b : ∀ i, Placement C D (β i)) :
    TypedReturns β where
  gates a := R.atPort (Placement.fold b a)
  one := R.one
  mul _ hm _ hn := R.mul hm hn
  adj _ hm := R.adj hm
  pair _ hm _ hn := R.pair hm hn
  trace _ hm := R.trace hm
  order e _ hm := R.move (Placement.arrange b e) hm

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    {A : Bundle C} {S : Set (Gate A D)}

def given (h1 : 1 ∈ S) (hi : ∀ c, Nonempty (A.port c)) (ha : ∀ T ∈ S, OpenCone S A Tᴴ) :
    Rules C D where
  atPort P := {M | P.Allows S M}
  one := Placement.allows_one h1 hi
  mul := Placement.Allows.mul
  adj h := Placement.Allows.adjoint h ha
  pair := Placement.Allows.pair
  trace := Placement.Allows.left
  move e h := Placement.Order.move e h
  reverse := Placement.Allows.reverse
  turn := Placement.Allows.turn

end Rules
end Holant.Six
