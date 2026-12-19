import Holant.ClassicalGridCompact
import Holant.ClassicalGridDual

/-!
# Capacity of a physical grid

The number of formal positions can be chosen at most the ambient
dimension. The estimate holds uniformly for every incidence and
hence supplies an arity bound for local slot tables.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open Change Conditional Replay

variable {X J α C D : Type} [Fintype X] [DecidableEq X] [Fintype J]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {E : J → Op X} {base : Cook.Directed.Bundle C} {S : Set (Gate base D)}
  {P : Placement C D X} {A : Audience α D} {R : Placement α D X} {K : Op X}

omit [DecidableEq X] in
theorem atomic_cost (h : Sectors E) (B : Conditional.Basis E) :
    (atomic B).cost ≤ Fintype.card X := by
  have h' : ∑ j, B.n j = Fintype.card B.Index := by
    change _ = Fintype.card (Σ j, Fin (B.n j))
    simp only [Fintype.card_sigma,Fintype.card_fin]
  refine le_trans (b := ∑ j, B.n j) ?_ ?_
  · unfold cost
    refine Finset.sum_le_sum fun j _ => ?_
    change (∑ _ : Unit, (Fintype.card (Fin (B.n j)) - 1)) ≤ _
    rw [Fintype.sum_unique,Fintype.card_fin]
    exact Nat.sub_le _ _
  rw [h',← Matrix.rank_one (R := ℂ) (n := B.Index),← B.isometry h]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

theorem bounded (H : Physical S) (h : RegisterAt A R S P K E)
    (ht : A.double R (flipGate (Equiv.prodComm X X))) :
    ∃ L : Grid E, L.Minimal (allowed P S A R) ∧ Fintype.card L.I ≤ Fintype.card X := by
  have hg := initial H h ht
  obtain ⟨L,hL⟩ := hg.minimal
  exact ⟨L.trim,L.minimal_trim hL,L.trim_bound.trans ((hL.2 _ hg).trans (atomic_cost h.sectors _))⟩

omit [Fintype J] [DecidableEq X] in
theorem slot_le (L : Grid E) (j : J) (i : L.I) : Fintype.card (L.T j i) ≤ Fintype.card X := by
  refine (Fintype.card_le_of_surjective _ (Change.Bundle.one (L.T j) i).onto).trans ?_
  rw [← Matrix.rank_one (R := ℂ) (n := Config (L.T j)),← L.iso]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

end Slot.Grid

end Holant.Pauli

