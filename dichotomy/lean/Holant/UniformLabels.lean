import Holant.UniformDetermined
import Holant.UniformCharacter

/-! Every supported weight is separated by an available direction.
Values at unused labels are free, and allow a uniform ambient index set. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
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

namespace Toral
open Holant.Cartan.Network
variable {N} (r : N.Toral) {J : Type} (pin : (Σ v,I v) ≃ J × Bool)

open Change.Torus Holant.Cartan Finset


variable {pin} (h : Aligned N.sides pin)

def directions (p : Σ v,I v) : Submodule ℝ (D → ℝ) where
  carrier := {x | x ∘ r.a p ∈ toral (N.returnSet p) (r.Q p)}
  zero_mem' := (toral (N.returnSet p) (r.Q p)).zero_mem
  add_mem' ha hb := (toral (N.returnSet p) (r.Q p)).add_mem ha hb
  smul_mem' c _ hx := (toral (N.returnSet p) (r.Q p)).smul_mem c hx

theorem distinguished (p : Σ v,I v) (d e : D) (ht : ∀ z ∈ r.directions p, z d = z e) : d = e := by
  have outside (x : D) (hx : x ∉ Set.range (r.a p)) :
      (fun i => if i = x then 1 else 0) ∈ r.directions p := by
    change (fun i => if r.a p i = x then 1 else 0) ∈ toral _ _
    have he : (fun i => if r.a p i = x then (1 : ℝ) else 0) = 0 :=
      funext fun i => ite_eq_right fun h => hx ⟨i,h⟩
    rw [he]
    exact Submodule.zero_mem _
  by_contra hn
  by_cases hd : d ∈ Set.range (r.a p)
  · by_cases he : e ∈ Set.range (r.a p)
    · obtain ⟨i,rfl⟩ := hd
      obtain ⟨j,rfl⟩ := he
      apply hn
      apply (r.names.names p i j).mpr
      intro z hz
      obtain ⟨x,hx,he⟩ := (r.names.names p).factor hz
      rw [he,he]
      exact ht x hx.1
    simpa [hn] using ht _ (outside _ he)
  simpa [Ne.symm hn] using ht _ (outside _ hd)

abbrev localDirections (v : V) := fun i => r.directions ⟨v,i⟩

theorem distinct (v : V) : Channel.Filtration.Local.Distinct (r.localDirections v) :=
  fun i => r.distinguished ⟨v,i⟩

end Toral
end Holant.Pauli.Sites
