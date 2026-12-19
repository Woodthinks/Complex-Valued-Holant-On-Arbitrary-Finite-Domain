import Holant.ClassicalGridCost

/-!
# Simultaneous factorization step

At a fixed formal slot, update every label by its own unitary.
Availability of the first new slot suffices for availability on
the whole updated grid. In a minimal grid one child is trivial
on every label.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open Change Conditional Replay

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X}
  {testGate : Op (X × X) → Prop} {L : Grid E} {i : L.I}

structure Cut (L : Grid E) (i : L.I) where
  A : J → Type
  B : J → Type
  [ca : ∀ j, Fintype (A j)]
  [cb : ∀ j, Fintype (B j)]
  [da : ∀ j, DecidableEq (A j)]
  [db : ∀ j, DecidableEq (B j)]
  [na : ∀ j, Nonempty (A j)]
  [nb : ∀ j, Nonempty (B j)]
  W : ∀ j, Matrix (L.T j i) (A j × B j) ℂ
  iso : ∀ j, (W j)ᴴ * W j = 1
  onto : ∀ j, W j * (W j)ᴴ = 1

attribute [instance] Cut.ca Cut.cb Cut.da Cut.db Cut.na Cut.nb

namespace Cut

variable (U : Cut L i)

def nextGrid : Grid E where
  I := added i
  T j := children (L.T j) i (U.A j) (U.B j)
  V j := replace (L.V j) i (U.W j)
  iso j := isometry (L.V j) i (U.W j) (L.iso j) (U.iso j)
  supp j := (support _ _ _ (U.onto j)).trans (L.supp j)

theorem joined :
    U.nextGrid.gate {none,some none} = L.gate {i} :=
  Finset.sum_congr rfl fun j _ => both (L.V j) i _ (U.onto j)

theorem preserved (k : ({i}ᶜ : Finset L.I)) :
    U.nextGrid.gate {some (some k)} = L.gate {k.1} :=
  Finset.sum_congr rfl fun j _ => other (L.V j) i _ (U.onto j) k

theorem ready (h : L.Ready testGate) (ht : Test E testGate)
    (hf : testGate (U.nextGrid.gate {none})) : U.nextGrid.Ready testGate := by
  intro k
  change added i at k
  rcases k with _|(_|k)
  · exact hf
  · have hb : testGate (U.nextGrid.gate {none,some none}) := U.joined.symm ▸ h i
    have he := paired (L := U.nextGrid) ht.sectors none (some none) (by exact nofun)
    rw [← he]
    exact ht.mul hf hb
  exact (congrArg testGate (U.preserved k).symm).mp (h k.1)

theorem cost_balance :
    U.nextGrid.cost + ∑ j, (Fintype.card (U.A j) - 1) * (Fintype.card (U.B j) - 1) =
    L.cost := by
  rw [cost,cost,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => change_cost (T := L.T j) i
    (dimension (T := L.T j) i (U.W j) (U.iso j) (U.onto j))

theorem trivial (h : L.Minimal testGate) (ht : Test E testGate)
    (hf : testGate (U.nextGrid.gate {none})) (j : J) :
    Subsingleton (U.A j) ∨ Subsingleton (U.B j) := by
  have le := h.2 _ (U.ready h.1 ht hf)
  have hz := U.cost_balance
  have h0 : ∑ j, (Fintype.card (U.A j) - 1) * (Fintype.card (U.B j) - 1) = 0 := by omega
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le _)).mp h0 j
    (Finset.mem_univ _)
  rw [mul_eq_zero,tsub_eq_zero_iff_le,tsub_eq_zero_iff_le,
    Fintype.card_le_one_iff_subsingleton,Fintype.card_le_one_iff_subsingleton] at he
  exact he

end Cut

end Slot.Grid

end Holant.Pauli

