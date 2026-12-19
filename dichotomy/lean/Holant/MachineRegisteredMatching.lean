import Holant.MachineRegisteredCycleWiring
import Holant.ScalarLocalPairing

/-! Completing the known local pure pairs suffices to use the ordinary
cycle indexing on a wholly registered candidate. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Tour.Pairing

variable {U J : Type} [Fintype U] [jFinite : Fintype J] {n : ℕ}
  (ends : U ⊕ (J × Bool) ≃ End n)

include ends jFinite in
private theorem free_card : Fintype.card U = (Fintype.card U / 2) * 2 := by
  have h := Fintype.card_congr ends
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at h
  omega

def completeEnds : ((Fin (Fintype.card U / 2) ⊕ J) × Bool) ≃ End n :=
  let u : Fin (Fintype.card U / 2) × Bool ≃ U := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using (free_card ends).symm)
  ((Equiv.sumProdDistrib _ _ Bool).trans (u.sumCongr (Equiv.refl _))).trans ends

def complete : Pairing n := fromEnds (completeEnds ends)

theorem complete_join (j : J) (b : Bool) :
    (complete ends).join (ends (.inr (j,b))) = ends (.inr (j,!b)) :=
  fromEnds_join (completeEnds ends) (.inr j) b

theorem wires_injective_of_visits {p : Path n} (hp : p.Proper) (pair : Fin (p.steps+1) → J)
    (side : Fin (p.steps+1) → Bool)
    (enter : ∀ i, ends (.inr (pair i,side i)) = p.position i)
    (exit : ∀ i, flip (ends (.inr (pair i,!(side i)))) = p.position (finRotate _ i)) :
    Function.Injective (Prod.fst ∘ p.position) := by
  apply Path.wires_injective hp (P := complete ends)
  intro i
  change flip ((complete ends).join (p.position i)) = _
  rw [← enter i,complete_join,exit]

end Holant.Oracle.Tour.Pairing
