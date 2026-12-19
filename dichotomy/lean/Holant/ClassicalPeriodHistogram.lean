import Holant.ClassicalPeriodEndpoints

/-!
# Rectangularity of independent histories

Endpoint sectors receive positive weights from live histories.
A single ordinary positive test gives the four-corner law for
their support, irrespective of the multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition


variable {I J X : Type} [Fintype I] [Fintype J] [DecidableEq J]
  {a b : I → J} {w : I → ℂ}

def scores (a b : I → J) (w : I → ℂ) (x y : J) :=
  ∑ i, if (a i,b i) = (x,y) then w i else 0

theorem score_table (P Q : J → Op X) :
    Reader.controlled P Q (scores a b w) = ∑ i, w i • (P (a i) ⊗ₖ Q (b i)) := by
  rw [← prod_diag,Display.diag]
  simp only [scores,Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (a i,b i) (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
    rfl
  intro j _ hj
  rw [ite_eq_right (fun he => hj he.symm),zero_smul]

omit [Fintype J] in
theorem score_nonneg (hw : ∀ i, 0 ≤ w i) (x y : J) : 0 ≤ scores a b w x y :=
  Finset.sum_nonneg fun i _ => by split <;> [exact hw i;exact le_rfl]

omit [Fintype J] in
theorem score_iff (hw : ∀ i, 0 ≤ w i) (x y : J) :
    scores a b w x y ≠ 0 ↔ ∃ i, a i = x ∧ b i = y ∧ w i ≠ 0 := by
  constructor
  · intro he
    by_contra! hn
    apply he
    apply Finset.sum_eq_zero
    intro i _
    split
    · next h => exact hn i (Prod.mk.inj h).1 (Prod.mk.inj h).2
    exact rfl
  rintro ⟨i,rfl,rfl,hi⟩
  exact (Finset.sum_pos' (fun j _ => by split <;> [exact hw j;exact le_rfl])
    ⟨i,Finset.mem_univ _,by rw [ite_eq_left rfl];exact lt_of_le_of_ne (hw i) hi.symm⟩).ne'

variable [Fintype X] [DecidableEq X] {P : J → Op X}

theorem score_rectangle (h : Sectors P) (hw : ∀ i, 0 ≤ w i)
    (hp : Reader.Pass (∑ i, w i • (P (a i) ⊗ₖ (P (b i))ᵀ))) {x y u v : J}
    (hx : scores a b w x u ≠ 0) (hy : scores a b w y u ≠ 0)
    (hv : scores a b w y v ≠ 0) : scores a b w x v ≠ 0 := by
  rw [← score_table (a := a) (b := b) P (fun j => (P j)ᵀ)] at hp
  have ht : Sectors (fun j => (P j)ᵀ) := h.turn (Equiv.refl X)
  have hh := minors h ht (score_nonneg hw) hp hx hy v
  exact (mul_ne_zero_iff.mp (hh ▸ mul_ne_zero hx hv)).2

end Route

end Holant.Pauli

