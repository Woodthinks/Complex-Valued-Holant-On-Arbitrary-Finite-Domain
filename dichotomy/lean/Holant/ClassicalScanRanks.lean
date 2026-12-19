import Holant.ClassicalScanGrid

/-!
# Reading the strict factor test from intrinsic dimensions
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli

open Matrix Channel MatchedSpace
open scoped Classical

namespace Slot.Grid

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]
  {E : J → Op X} {L : Grid E} {i : L.I}

theorem Cut.drop_iff (U : Cut L i) :
    U.nextGrid.cost < L.cost ↔
      ∃ j, 1 < Fintype.card (U.A j) ∧ Fintype.card (U.A j) < Fintype.card (L.T j i) := by
  have he (j : J) := dimension (T := L.T j) i (U.W j) (U.iso j) (U.onto j)
  constructor
  · intro h
    by_contra! ha
    have hz := U.cost_balance
    have z : ∑ j, (Fintype.card (U.A j) - 1) * (Fintype.card (U.B j) - 1) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rcases le_or_gt (Fintype.card (U.A j)) 1 with hA | hA
      · rw [Nat.sub_eq_zero_of_le hA,zero_mul]
      have hB := ha j hA
      rw [he] at hB
      have hle : Fintype.card (U.B j) ≤ 1 := by
        by_contra! hn
        have hl := Nat.mul_lt_mul_of_pos_left hn (Nat.zero_lt_of_lt hA)
        rw [mul_one] at hl
        exact hl.not_ge hB
      rw [Nat.sub_eq_zero_of_le hle,mul_zero]
    omega
  rintro ⟨j,hA,hB⟩
  by_contra! hn
  rcases U.unchanged hn j with hc | hc
  · exact hA.not_ge (Fintype.card_le_one_iff_subsingleton.mpr hc)
  have hb := Fintype.card_le_one_iff_subsingleton.mpr hc
  rw [he] at hB
  exact hB.not_ge (by simpa using Nat.mul_le_mul_left (Fintype.card (U.A j)) hb)

theorem split_drop (i : L.I) (M : Blocks X Y) (e : Fin M.n ≃ J)
    (U : ∀ j, Split (L.position i j) M (e.symm j)) :
    (splitter i M e U).nextGrid.cost < L.cost ↔
      ∃ j, 1 < M.a j ∧ M.a j < Fintype.card (L.T (e j) i) := by
  rw [Cut.drop_iff]
  change (∃ j, 1 < Fintype.card (Fin (M.a (e.symm j))) ∧
    Fintype.card (Fin (M.a (e.symm j))) < Fintype.card (L.T j i)) ↔ _
  simp only [Fintype.card_fin]
  constructor
  · rintro ⟨j,hj,hb⟩
    exact ⟨e.symm j,hj,by rwa [Equiv.apply_symm_apply]⟩
  rintro ⟨j,hj,hb⟩
  refine ⟨e j,?_⟩
  rw [Equiv.symm_apply_apply]
  exact ⟨hj,hb⟩

end Slot.Grid

end Holant.Pauli

