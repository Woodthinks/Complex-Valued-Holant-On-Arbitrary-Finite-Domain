import Holant.TorusPattern
import Holant.ChannelFlagCoding
import Holant.WeightTable

/-! A physical instance supplies all local data of the simultaneous
deletion theorem. Prices may subsequently vary throughout the rational
part of the sum of the incidence weight spaces. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Pauli.Sites
open Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Holant.Pauli.Torus
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] (N : Sites S I (fun _ => D))

structure Toral where
  c : V → ℂ
  hc : ∀ v, c v ≠ 0
  L : Holant.Pauli.Torus.System N.returnSet (N.rescaled c) N.sides N.orientedEquiv
  T : L.Choices
  Q : ∀ p, Rot (N.Kept p)
  frames : System.Diagonal T Q
  a : ∀ p, N.Kept p → D
  names : System.Named N.returnSet Q N.sides N.orientedEquiv a

theorem toral_exists [DecidableEq D] (H : Physical S) : Nonempty N.Toral := by
  obtain ⟨c,hc,L,⟨T⟩⟩ := N.tori H
  obtain ⟨Q,hQ⟩ := System.diagonal_exists T
  obtain ⟨a,ha⟩ := hQ.names N.code
  exact ⟨c,hc,L,T,Q,hQ,a,ha⟩

namespace Toral
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

abbrev tuples (v : V) := System.supportAt r.Q (N.rescaled r.c) v
abbrev P := System.pattern pin r.Q (N.rescaled r.c) r.a
abbrev prices := System.prices pin N.returnSet r.Q r.a
abbrev values := System.variation N.returnSet r.Q (N.rescaled r.c)
abbrev prob := System.law r.Q (N.rescaled r.c)

variable [DecidableEq D] [Fintype J] (H : Physical S)
include H in
theorem filters (v : V) :
    Change.Torus.Tiltable (fun i => N.returnSet ⟨v,i⟩) (System.localQ r.Q v)
      (N.rescaled r.c v) :=
  ((N.included v).scale (r.c v)).tiltable H (r.L.spot v) _

omit [Fintype J] in
include H in
theorem stable : (r.P pin).Stable r.values r.prob :=
  System.stability r.frames r.names (r.filters H) pin

variable {pin}
include H in
theorem law (h : Aligned N.sides pin) : (r.P pin).Law (r.prices pin) r.values r.prob :=
  System.balance r.frames r.names h (r.filters H)

include H in
theorem deletion [Nonempty V] (h : Aligned N.sides pin) {s : (Σ v,r.tuples v) → ℚ}
    (hs : Weight.lift s ∈ Weight.Pattern.variations r.values) :
    Nonempty ((r.P pin).Selection (r.prices pin) s) :=
  (r.law H h).delete (r.stable pin H) hs

end Toral
end Holant.Pauli.Sites
