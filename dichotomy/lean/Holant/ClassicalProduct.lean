import Holant.ClassicalTensor

/-!
# Joint registration of independent physical positions

Collecting the positions has no cost in terms of new test assumptions.
A one-dimensional position always has the trivial one-line register.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Physical

open Mixing

variable {C D X Y G K : Type}
  (P : Placement C D X) (Q : Placement C D Y)

abbrev fstTag (X Y : Type) (d : Bool) := position X Y (false,d)
abbrev sndTag (X Y : Type) (d : Bool) := position X Y (true,d)

theorem interleave :
    Placement.Order (matrices (P.pair Q)) ((matrices P).pair (matrices Q))
      (weave X Y X Y) := by
  rw [matrices,dual_pair]
  exact Placement.arrange (positions P Q) (weave_layout (fstTag X Y false)
    (sndTag X Y false) (fstTag X Y true) (sndTag X Y true))

variable [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {A : Bundle C} {S : Set (Gate A D)} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype G] [AddCommGroup G]
  [Fintype K] [AddCommGroup K] (H : Physical S)

def Present (S : Set (Gate A D)) (P : Placement C D X) (T : Projective X G) :=
  ((matrices P).pair (matrices P)).Allows S (Register.control T.lineProjector T.lineProjector)

variable {P Q}

include H in
theorem present_pair {T : Projective X G} {V : Projective Y K}
    (he : Present S P T) (hf : Present S Q V) :
    Present S (P.pair Q) (T.tensor V) := by
  let Γ := Placement.returns (positions P Q) H.identity H.ports H.adjoint
  let a := (fstTag X Y false).pair (fstTag X Y true)
  let b := (sndTag X Y false).pair (sndTag X Y true)
  have h1 : Register.control T.lineProjector T.lineProjector ∈ Γ.gates (a.pair a) := he
  have h2 : Register.control V.lineProjector V.lineProjector ∈ Γ.gates (b.pair b) := hf
  have h3 := Triangle.pair_control h1 h2
  rw [Present,T.tensor_control V]
  exact ((interleave P Q).parallel (interleave P Q)).move h3

include H in
theorem present_trivial [Subsingleton X] (P : Placement C D X) :
    Present S P (Projective.trivial X) := by
  let T := Projective.trivial X
  have he := T.line_resolution.total
  rw [MatchedSpace.single_sum (inferInstance : Subsingleton (Fin 1)) 0] at he
  have hh : Register.control T.lineProjector T.lineProjector = 1 := by
    rw [Register.control,MatchedSpace.single_sum (inferInstance : Subsingleton (Fin 1)) 0,
      he,Matrix.one_kronecker_one]
  change ((matrices P).pair (matrices P)).Allows S (Register.control T.lineProjector T.lineProjector)
  rw [hh]
  exact Placement.allows_one H.identity H.ports

structure Registration (S : Set (Gate A D)) (P : Placement C D X) where
  G : Type
  [size : Fintype G]
  [group : AddCommGroup G]
  T : Projective X G
  present : Present S P T

attribute [instance] Registration.size Registration.group

omit [DecidableEq D] [Nonempty D] [Nonempty X] in
theorem registration (h : Registered S P) : Nonempty (Registration S P) := by
  obtain ⟨n,hg,T,_,he⟩ := h
  exact ⟨⟨Fin n,T,he⟩⟩

def Registration.pair (u : Registration S P) (v : Registration S Q) :
    Registration S (P.pair Q) :=
  ⟨u.G × v.G,u.T.tensor v.T,H.present_pair u.present v.present⟩

end Physical

end Holant.Pauli

