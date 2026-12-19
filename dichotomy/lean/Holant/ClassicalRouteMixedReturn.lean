import Holant.ClassicalRouteChoiceScale
import Holant.ClassicalRouteReadPeriodic

/-! A common bounded power reads an ordinary physical gate from a mixture
of pure and product returns. A normalized product contributes the identity
on its slot with the same spectator projection. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Route.Periodic

open Matrix Holant.Channel Holant.Cook.Directed ClassicalSum.Cycle.Transition
open Slot.Hilbert Slot.Toral Conditional

variable {C D X J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Nonempty D] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
    {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {U : Placement C D X}
    {P : J → Op (X × X)} {r : J → J → Map (X × X) (X × X) → Prop} {m : ℕ}
    (W : Periodic S (Physical.matrices U) P r m)
    {A B : J → Type} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] [∀ j, DecidableEq (A j)]
    [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)] [∀ j, DecidableEq (B j)]

theorem ordinary_mixed (H : Pauli.Physical S) (hm : 0 < m) (hP : Sectors P)
    (V : ∀ j, Matrix X (A j × B j) ℂ) (M : ∀ j, Op (A j))
    (hi : ∀ j, (V j)ᴴ * V j = 1) (hM : ∀ j, Proportional (M j))
    (hreturn : ∀ j,
      (∃ F : Op (X × X),
        Pure (P j) (P j) F (expand (lift (V j)) (adjointAction (M j))) ∧
          W.reference j = ClassicalSum.Cycle.Transition.C F
            (expand (lift (V j)) (adjointAction (M j)))) ∨
      (W.reference j = Z (P j) (P j) ∧ P j = space (V j) ∧ M j = 1)) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card (X × X) ^ Fintype.card J ∧
      ∃ z : J → ℂ, (∀ j, z j ≠ 0) ∧
        U.Allows S (∑ j, z j • Slot.action (V j) (M j ^ (W.power * n))) := by
  apply W.ordinary H hm hP V M hi hM
  intro j
  rcases hreturn j with ⟨F, hF, hEq⟩ | ⟨hEq, hspace, hOne⟩
  · exact (W.block j).inverse_smul_of_pure hF hEq
  · obtain ⟨s, hs, h⟩ := (W.block j).inverse_smul_of_product hEq
    refine ⟨s, hs, h.trans ?_⟩
    rw [hspace, hOne, Slot.Toral.action_one, Channel.expand, Matrix.mul_one, space]

end Holant.Pauli.Route.Periodic
