import Holant.TorusCoding

/-! Separate the unused coordinates by an extra label without enlarging
the alphabet. Active labels are unchanged at both endpoints. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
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

def active (c : J) := Set.range (N.code (pin.symm (c,false)))

def spare (c : J) : D :=
  if h : ∃ d, d ∉ Set.range (r.a (pin.symm (c,false))) then h.choose else Classical.arbitrary D

def refined (c : J) (d : D) := if d ∈ active (N := N) pin c then r.name pin c d else r.spare pin c

theorem spare_outside (c : J) {d : D} (hd : d ∉ active (N := N) pin c) :
    r.spare pin c ∉ Set.range (r.a (pin.symm (c,false))) := by
  let p := pin.symm (c,false)
  have h : ∃ d, d ∉ Set.range (r.a p) := by
    by_contra! hn
    have he := Fintype.card_lt_of_injective_of_notMem (N.code p) (N.code p).injective hd
    exact he.not_ge (Fintype.card_le_of_surjective (r.a p) hn)
  unfold spare
  rw [dite_eq_left h]
  exact h.choose_spec

theorem refined_eq (c : J) (d e : D) :
    r.refined pin c d = r.refined pin c e ↔
      (d ∈ active (N := N) pin c ∧ e ∈ active (N := N) pin c ∧ r.name pin c d = r.name pin c e) ∨
      (d ∉ active (N := N) pin c ∧ e ∉ active (N := N) pin c) := by
  have hn (u : D) (hu : u ∉ active (N := N) pin c) (v : D) :
      r.name pin c v ≠ r.spare pin c := fun he => r.spare_outside pin c hu ⟨_,he⟩
  by_cases hd : d ∈ active (N := N) pin c <;> by_cases he : e ∈ active (N := N) pin c
  · simp [refined,hd,he]
  · simp [refined,hd,he,hn e he d]
  · simp [refined,hd,he,(hn d hd e).symm]
  simp [refined,hd,he]

variable {pin}
theorem active_port (h : Aligned N.sides pin) (p : Σ v,I v) :
    active (N := N) pin (pin p).1 = Set.range (N.code p) := by
  apply h.at_port (fun p => Set.range (N.code p)) _ p
  intro t
  have he : N.code (dst N.sides t) ∘ N.orientedEquiv t = N.code (src N.sides t) :=
    funext (N.code_oriented t)
  exact (Function.Surjective.range_comp (N.orientedEquiv t).surjective _).symm.trans
    (congrArg Set.range he)

theorem refined_code (h : Aligned N.sides pin) (p : Σ v,I v) (i : N.Kept p) :
    r.refined pin (pin p).1 (N.code p i) = r.a p i := by
  rw [refined,active_port h,ite_eq_left (Set.mem_range_self i),r.name_code h]

theorem refined_notin (h : Aligned N.sides pin) (p : Σ v,I v) {d : D}
    (hd : d ∉ Set.range (N.code p)) :
    r.refined pin (pin p).1 d ∉ Set.range (r.a p) := by
  rw [← active_port h] at hd
  rintro ⟨i,hi⟩
  rw [← r.refined_code h] at hi
  rcases (r.refined_eq pin _ _ _).mp hi with ht|ht
  · exact hd ht.2.1
  exact ht.1 (by rw [active_port h]; exact Set.mem_range_self _)

end Toral
end Holant.Pauli.Sites
