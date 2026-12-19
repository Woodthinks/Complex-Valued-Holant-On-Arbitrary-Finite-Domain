import Holant.ClassicalSpreadRead
import Holant.ClassicalSpreadFormula

/-!
# Closing the spectator incidences

Restriction to a single incidence traces out all other visible
left coordinates. Each contributes its selected multiplicity once.
The right placement keeps the original vertex array intact.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

namespace Array

open Change

variable {H Y I A C Z W : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) (a : Config J)
  (t : H) (i : (L t).I)
  [Fintype I] [DecidableEq A] [DecidableEq C] [DecidableEq W] [DecidableEq Z]

def align (B : H → Type) [∀ t, Nonempty (B t)] (Y : Type) (t : H) :=
  (Mixing.across (B t) Y (rest B t)).trans ((readOne B t).symm.prodCongr (Equiv.refl Y))

def drop (t : H) (R : Op (Config B × Y)) : Op (B t × Y) :=
  left (R.submatrix (align B Y t) (align B Y t))

theorem drop_simple (A : Op (B t)) (R : Op (rest B t)) (T : Op Y) :
    drop t ((A ⊗ₖ R).submatrix (readOne B t) (readOne B t) ⊗ₖ T) =
      trace R • (A ⊗ₖ T) := by
  have he : ((A ⊗ₖ R).submatrix (readOne B t) (readOne B t) ⊗ₖ T).submatrix
      (align B Y t) (align B Y t) = ((A ⊗ₖ T) ⊗ₖ R) := by
    ext ⟨⟨x,y⟩,z⟩ ⟨⟨u,v⟩,w⟩
    let e := readOne B t
    change (A ⊗ₖ R) (e (e.symm (x,z))) (e (e.symm (u,w))) * T y v = _
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact mul_right_comm _ _ _
  rw [drop,he,left_tensor]

theorem drop_sum (F : I → Op (Config B × Y)) :
    drop t (∑ k, F k) = ∑ k, drop t (F k) := by
  ext x y
  simp only [drop,left,Matrix.of_apply,Matrix.submatrix_apply,Matrix.sum_apply]
  rw [Finset.sum_comm]

theorem drop_smul (c : ℂ) (R : Op (Config B × Y)) :
    drop t (c • R) = c • drop t R := by
  exact left_smul _ _

omit [DecidableEq A] [DecidableEq C] in
theorem padded_sum (F : I → Op (A × C)) :
    padded Z W (∑ k, F k) = ∑ k, padded Z W (F k) := by
  ext ⟨⟨a,z⟩,⟨c,w⟩⟩ ⟨⟨b,u⟩,⟨d,v⟩⟩
  simp only [padded_apply,Matrix.sum_apply,Finset.sum_mul]

omit [DecidableEq A] [DecidableEq C] in
theorem padded_pair (P : Op A) (Q : Op C) :
    padded Z W (P ⊗ₖ Q) = ((P ⊗ₖ (1 : Op Z)) ⊗ₖ (Q ⊗ₖ (1 : Op W))) := by
  ext ⟨⟨a,z⟩,⟨c,w⟩⟩ ⟨⟨b,u⟩,⟨d,v⟩⟩
  rw [padded_apply]
  exact mul_mul_mul_comm _ _ _ _

variable [Fintype C] [Fintype W]

theorem drop_padded (V : Matrix Y (C × W) ℂ) (M : Op ((L t).T (a t) i × C)) :
    drop t (expand (Slot.chart (chart L a) (⟨t,i⟩ : Positions L) ⊗ₖ V)
      (padded (rest (Row L a) ⟨t,i⟩) W M)) =
      (Fintype.card (rest (Grouped L a) t) : ℂ) •
        expand (Slot.chart ((L t).V (a t)) i ⊗ₖ V)
          (padded (rest ((L t).T (a t)) i) W M) := by
  have he (p q : (L t).T (a t) i × C) (z : ℂ) :
      Matrix.single p q z = Matrix.single p.1 q.1 z ⊗ₖ Matrix.single p.2 q.2 1 := by
    rw [Matrix.single_kronecker_single,mul_one]
  have ht : trace (otherMap L a t * (otherMap L a t)ᴴ) =
      (Fintype.card (rest (Grouped L a) t) : ℂ) := by
    rw [Matrix.trace_mul_comm,other_iso,Matrix.trace_one]
  have g (P : Op ((L t).T (a t) i)) (Q : Op C) :
      drop t (expand (Slot.chart (chart L a) (⟨t,i⟩ : Positions L) ⊗ₖ V)
        (padded (rest (Row L a) ⟨t,i⟩) W (P ⊗ₖ Q))) =
        (Fintype.card (rest (Grouped L a) t) : ℂ) •
          expand (Slot.chart ((L t).V (a t)) i ⊗ₖ V)
            (padded (rest ((L t).T (a t)) i) W (P ⊗ₖ Q)) := by
    rw [padded_pair,padded_pair,expand_pair,expand_pair]
    change drop t (action (Slot.chart (chart L a) (⟨t,i⟩ : Positions L)) P ⊗ₖ action V Q) =
      _ • (action (Slot.chart ((L t).V (a t)) i) P ⊗ₖ action V Q)
    erw [split_element L a t i P,drop_simple,ht]
  rw [Matrix.matrix_eq_sum_single M]
  simp only [padded_sum,expand_sum,drop_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [he]
  exact g _ _

end Array

end Slot

end Holant.Pauli

