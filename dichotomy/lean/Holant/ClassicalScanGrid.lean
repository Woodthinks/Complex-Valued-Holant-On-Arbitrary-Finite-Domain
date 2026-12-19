import Holant.ClassicalGridTerminal

/-!
# Refinement by a matched factor

A controlled cut has a computable first exchange. Splitting the
corresponding tensor factor either lowers the integer cost or leaves
every local factor trivial on one side.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open MatchedSpace

variable {X J Y : Type} [Fintype X] [Fintype J] [Fintype Y] {E : J → Op X}
  {testGate : Op (X × X) → Prop} {L : Grid E} (i : L.I)
  (M : Blocks X Y) (e : Fin M.n ≃ J)

theorem Cut.unchanged {i : L.I} (U : Cut L i) (le : L.cost ≤ U.nextGrid.cost) (j : J) :
    Subsingleton (U.A j) ∨ Subsingleton (U.B j) := by
  have hz := U.cost_balance
  have h0 : ∑ j, (Fintype.card (U.A j) - 1) * (Fintype.card (U.B j) - 1) = 0 := by omega
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp h0 j
    (Finset.mem_univ _)
  rw [mul_eq_zero,tsub_eq_zero_iff_le,tsub_eq_zero_iff_le,
    Fintype.card_le_one_iff_subsingleton,Fintype.card_le_one_iff_subsingleton] at he
  exact he

theorem step (h : L.Ready testGate) (ht : Test E testGate)
    (hg : testGate (Center.exchangeGate M))
    (he : ∀ k, E (e k) = block M k)
    (hs : ∀ j, Center.sector M (e.symm j) ≤ LinearMap.range (action (L.position i j))) :
    ∃ S : ∀ j, Split (L.position i j) M (e.symm j),
      (splitter i M e S).nextGrid.Ready testGate ∧
      ((splitter i M e S).nextGrid.cost < L.cost ∨ ∀ j,
      Subsingleton (M.A (e.symm j)) ∨ Subsingleton (Fin (S j).n)) := by
  have hh (j : J) : Nonempty (Split (L.position i j) M (e.symm j)) := by
    apply Slot.split M _ (chart_iso (L.iso j) i) _ (hs j)
    rw [chart_support,L.supp,← he,Equiv.apply_symm_apply]
  let S := fun j => Classical.choice (hh j)
  refine ⟨S,(splitter i M e S).ready h ht ?_,or_iff_not_imp_left.mpr ?_⟩
  · rw [split_gate]
    exact hg
  intro le
  exact (splitter i M e S).unchanged (not_lt.mp le)

end Slot.Grid


end Holant.Pauli

