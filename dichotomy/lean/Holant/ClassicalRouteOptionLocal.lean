import Holant.ClassicalRouteOptionCoverage
import Holant.ClassicalRouteDescent

/-! Exact option enumerations and pointwise comparisons provide both
menu directions for the passage. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Route.Passage
open Matrix Channel Cook.Directed ClassicalSum.Cycle Oracle.Transfer
open scoped Classical

variable {α D X Y O K : Type} [Fintype α] [DecidableEq α] [Fintype D] [DecidableEq D]
  [Nonempty D] {G : Bundle α} {S : Set (Gate G D)} [CommRing O] [Field K]
  {b d n : ℕ} {A : Oracle.Transfer.Visits X b d ℂ n} {B : Oracle.Transfer.Visits Y b d K n}
  {φ : O →+* ℂ} {ρ : O →+* K} (L : Passage S φ ρ A B)

omit [DecidableEq D] [Nonempty D] in
/-- The four covers permit each side to enumerate different local label
representatives; the relation still compares every present option. -/
theorem local_of_option_covers {A₀ B₀ : Type} {A₁ B₁ : Fin (n+1) → Type}
    (left₀ : List A₀) (right₀ : List B₀)
    (left₁ : ∀ i,List (A₁ i)) (right₁ : ∀ i,List (B₁ i))
    (enter₀ : A₀ → Option (Key b d ℂ)) (enter₁ : B₀ → Option (Key b d K))
    (step₀ : ∀ i,A₁ i → Option (Key b d ℂ))
    (step₁ : ∀ i,B₁ i → Option (Key b d K))
    (initialLeft : A.initial = left₀.filterMap enter₀)
    (initialRight : B.initial = right₀.filterMap enter₁)
    (optionsLeft : ∀ i,A.options i = (left₁ i).filterMap (step₀ i))
    (optionsRight : ∀ i,B.options i = (right₁ i).filterMap (step₁ i))
    (startRight : ∀ a ∈ right₀,∃ b ∈ left₀,Option.Rel L.initial (enter₀ b) (enter₁ a))
    (startLeft : ∀ a ∈ left₀,∃ b ∈ right₀,Option.Rel L.initial (enter₀ a) (enter₁ b))
    (stepRight : ∀ i a, a ∈ right₁ i → ∃ b ∈ left₁ i,
      Option.Rel (L.localRel i) (step₀ i b) (step₁ i a))
    (stepLeft : ∀ i a, a ∈ left₁ i → ∃ b ∈ right₁ i,
      Option.Rel (L.localRel i) (step₀ i a) (step₁ i b)) : L.Local where
  source := by
    rw [initialLeft,initialRight]
    exact filterMap_cover_right left₀ right₀ enter₀ enter₁ startRight
  target := by
    rw [initialLeft,initialRight]
    exact filterMap_cover_left left₀ right₀ enter₀ enter₁ startLeft
  first := by
    intro i
    rw [optionsLeft i,optionsRight i]
    exact filterMap_cover_right (left₁ i) (right₁ i) (step₀ i) (step₁ i) (stepRight i)
  second := by
    intro i
    rw [optionsLeft i,optionsRight i]
    exact filterMap_cover_left (left₁ i) (right₁ i) (step₀ i) (step₁ i) (stepLeft i)

omit [DecidableEq D] [Nonempty D] in
/-- Compare only keys which actually occur in the filtered menus. -/
theorem local_of_present_option_covers {A₀ B₀ : Type} {A₁ B₁ : Fin (n+1) → Type}
    (left₀ : List A₀) (right₀ : List B₀)
    (left₁ : ∀ i,List (A₁ i)) (right₁ : ∀ i,List (B₁ i))
    (enter₀ : A₀ → Option (Key b d ℂ)) (enter₁ : B₀ → Option (Key b d K))
    (step₀ : ∀ i,A₁ i → Option (Key b d ℂ))
    (step₁ : ∀ i,B₁ i → Option (Key b d K))
    (initialLeft : A.initial = left₀.filterMap enter₀)
    (initialRight : B.initial = right₀.filterMap enter₁)
    (optionsLeft : ∀ i,A.options i = (left₁ i).filterMap (step₀ i))
    (optionsRight : ∀ i,B.options i = (right₁ i).filterMap (step₁ i))
    (startRight : ∀ a ∈ right₀,∀ v,enter₁ a = some v →
      ∃ b ∈ left₀,Option.Rel L.initial (enter₀ b) (some v))
    (startLeft : ∀ a ∈ left₀,∀ u,enter₀ a = some u →
      ∃ b ∈ right₀,Option.Rel L.initial (some u) (enter₁ b))
    (stepRight : ∀ i a, a ∈ right₁ i → ∀ v,step₁ i a = some v →
      ∃ b ∈ left₁ i,Option.Rel (L.localRel i) (step₀ i b) (some v))
    (stepLeft : ∀ i a, a ∈ left₁ i → ∀ u,step₀ i a = some u →
      ∃ b ∈ right₁ i,Option.Rel (L.localRel i) (some u) (step₁ i b)) : L.Local where
  source := by
    rw [initialLeft,initialRight]
    exact filterMap_cover_right_present left₀ right₀ enter₀ enter₁ startRight
  target := by
    rw [initialLeft,initialRight]
    exact filterMap_cover_left_present left₀ right₀ enter₀ enter₁ startLeft
  first := by
    intro i
    rw [optionsLeft i,optionsRight i]
    exact filterMap_cover_right_present (left₁ i) (right₁ i) (step₀ i) (step₁ i) (stepRight i)
  second := by
    intro i
    rw [optionsLeft i,optionsRight i]
    exact filterMap_cover_left_present (left₁ i) (right₁ i) (step₀ i) (step₁ i) (stepLeft i)

end Holant.Pauli.Route.Passage
