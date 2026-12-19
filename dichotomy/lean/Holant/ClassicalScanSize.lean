import Holant.ClassicalScanCost

/-!
# Compacting any physical factorization

Trimming dimensions equal to one at all labels gives a legal profile
regardless of the order of the preceding label and slot refinements.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Grid

open Change Conditional Replay

variable {X J : Type} [Fintype X] [Fintype J] {E : J → Op X}

omit [Fintype J] in
theorem card_slots (L : Grid E) (B : Conditional.Basis E) (j : J) :
    Fintype.card (Config (L.T j)) = B.n j := by
  have ht := trace_mul_comm (L.V j) (L.V j)ᴴ
  have he := trace_mul_comm (B.inc j) (B.inc j)ᴴ
  rw [L.iso,L.supp,trace_one] at ht
  rw [B.iso,B.proj,trace_one,Fintype.card_fin] at he
  exact Nat.cast_injective (R := ℂ) (ht.symm.trans he)

theorem cost_bound (L : Grid E) (h : Sectors E) : L.cost ≤ Fintype.card X := by
  let B := h.basis
  have h' : ∑ j, B.n j = Fintype.card B.Index := by
    change _ = Fintype.card (Σ j, Fin (B.n j))
    simp only [Fintype.card_sigma,Fintype.card_fin]
  refine le_trans (b := ∑ j, B.n j) ?_ ?_
  · unfold cost
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← card_slots L B]
    simp only [Config,Fintype.card_pi]
    have hs (s : Finset L.I) :
        (∑ i ∈ s, (Fintype.card (L.T j i) - 1)) + 1 ≤ ∏ i ∈ s, Fintype.card (L.T j i) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi,Finset.prod_insert hi]
        have hm := Nat.mul_le_mul_right (∑ k ∈ s, (Fintype.card (L.T j k) - 1))
          (show 1 ≤ Fintype.card (L.T j i) from Fintype.card_pos)
        rw [one_mul] at hm
        refine le_trans ?_ (Nat.mul_le_mul_left (Fintype.card (L.T j i)) ih)
        rw [Nat.mul_add,mul_one]
        have hh : 1 ≤ Fintype.card (L.T j i) := Fintype.card_pos
        omega
    exact (Nat.le_succ _).trans (hs _)
  rw [h',← Matrix.rank_one (R := ℂ) (n := B.Index),← B.isometry h]
  exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_card_height _)

theorem Ready.trim {L : Grid E} {testGate : Op (X × X) → Prop} (h : L.Ready testGate) :
    L.trim.Ready testGate :=
  fun i => (congrArg testGate (L.trim_gate i).symm).mp (h _)

end Slot.Grid

end Holant.Pauli

