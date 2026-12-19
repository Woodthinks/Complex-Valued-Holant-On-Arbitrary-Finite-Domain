import Holant.ScalarRetag

/-! A uniform bound for the number of starting sheets in a local
probe, independent of all coordinates and of the ambient graph. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Local
open Finset
open scoped Classical
variable {E X : Type} {L : E → Type} [Fintype E] [Fintype X] [∀ e,Fintype (L e)]
    (a : ∀ e, X → L e)


abbrev Format (r s d : ℕ) :=
  Σ i : Fin (r+1), Σ j : Fin (s+1), Fin i.val → Fin (j.val+1) → Fin d

theorem degree (r s d : ℕ) :
    ∃ b : ℕ, ∀ (E X : Type) (L : E → Type) [Fintype E] [Fintype X]
      [Nonempty X] [∀ e,Fintype (L e)] (a : ∀ e,X → L e),
      Fintype.card E ≤ r → Fintype.card X ≤ s → (∀ e,Fintype.card (L e) ≤ d) →
      ∃ m n, m ≤ b ∧ Samples a m n := by
  choose m n h using fun i : Format r s d => samples i.2.2
  refine ⟨∑ i, m i,?_⟩
  intro E X L _ _ _ _ a he hx hl
  let i : Fin (r+1) := ⟨_,Nat.lt_succ_of_le he⟩
  let j : Fin (s+1) := ⟨Fintype.card X - 1,Nat.lt_succ_of_le ((Nat.sub_le _ _).trans hx)⟩
  let u : E ≃ Fin i.val := Fintype.equivFin E
  let v : X ≃ Fin (j.val+1) := Fintype.equivFinOfCardEq
    (Nat.sub_add_cancel (show 1 ≤ Fintype.card X from Fintype.card_pos)).symm
  let l (e : E) : L e ↪ Fin d :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (hl e))
  let y : Format r s d := ⟨i,j,fun t x => l (u.symm t) (a (u.symm t) (v.symm x))⟩
  have ha (e x) : y.2.2 (u e) (v x) = l e (a e x) := by
    simp only [y,Equiv.symm_apply_apply]
    exact congrArg (fun j => l j (a j x)) (u.symm_apply_apply e)
  obtain ⟨nn,hh⟩ := retag a u v l ha (h y)
  exact ⟨m y,nn,single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ _),hh⟩

end Holant.PhaseFlow.Local
