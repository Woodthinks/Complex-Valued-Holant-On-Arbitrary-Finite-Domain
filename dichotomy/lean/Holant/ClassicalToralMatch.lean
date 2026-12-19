import Holant.ClassicalToralChange

/-!
# Compatibility on the weight classes

An invertible physical passage identifies the equivalence relations
read by the two mark functions. The scalar attached to a normalized
bond is common to both orientations.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel
open scoped MatrixOrder ComplexOrder Classical

variable {X Y D : Type} {M : Matrix X Y ℂ}

def Matches (u : X → D) (v : Y → D) (M : Matrix X Y ℂ) : Prop :=
  ∀ x x' y y', M x y ≠ 0 → M x' y' ≠ 0 → (u x = u x' ↔ v y = v y')

theorem Preserves.matches {L : Submodule ℝ (X → ℝ)} {K : Submodule ℝ (Y → ℝ)}
    (h : Preserves L K M) {u : X → D} {v : Y → D}
    (hu : ∀ x x', u x = u x' ↔ ∀ p ∈ L, p x = p x')
    (hv : ∀ y y', v y = v y' ↔ ∀ p ∈ K, p y = p y') :
    Matches u v M := by
  intro x x' y y' a b
  rw [hu,hv]
  constructor
  · intro e p hp
    obtain ⟨q,hq,g⟩ := h.back p hp
    exact (g y x a).trans ((e q hq).trans (g y' x' b).symm)
  intro e p hp
  obtain ⟨q,hq,g⟩ := h.there p hp
  exact (g x y a).trans ((e q hq).trans (g x' y' b).symm)

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def Proportional (M : Matrix X Y ℂ) : Prop :=
  ∃ c : ℂ, 0 < c ∧ M * Mᴴ = c • (1 : Op X) ∧ Mᴴ * M = c • (1 : Op Y)

end Slot.Toral

end Holant.Pauli

