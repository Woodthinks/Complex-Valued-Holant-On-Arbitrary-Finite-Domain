import Holant.ClassicalLiftReshape

/-!
# Two copies of a gate sharing a position

A local exchange on each side of a joint marginal acts on both
copies. The interleaving formulas apply equally to two factors
of one incidence and to factors on different incidences.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

open Mixing

variable {X Y A B C D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Fintype C] [Fintype D]

def across (P : Op (X × X)) (Q : Op (Y × Y)) : Op ((X × Y) × (X × Y)) :=
  (P ⊗ₖ Q).submatrix (weave X Y X Y) (weave X Y X Y)

omit [Fintype X] [Fintype Y] in
theorem turn_across (P : Op (X × X)) (Q : Op (Y × Y)) :
    turn (across P Q) = across (turn P) (turn Q) := rfl

theorem across_mul (P R : Op (X × X)) (Q S : Op (Y × Y)) :
    across P Q * across R S = across (P * R) (Q * S) := by
  rw [across,across,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]
  rfl

omit [Fintype X] [Fintype Y] [Fintype A] [Fintype C] in
theorem duplicate (U : Matrix X A ℂ) (V : Matrix Y C ℂ) :
    ((U ⊗ₖ U) ⊗ₖ (V ⊗ₖ V)).submatrix (weave X Y X Y) (weave A C A C) =
      ((U ⊗ₖ V) ⊗ₖ (U ⊗ₖ V)) := by
  ext ⟨⟨x,y⟩,⟨z,w⟩⟩ ⟨⟨a,b⟩,⟨c,d⟩⟩
  exact mul_mul_mul_comm _ _ _ _

omit [Fintype X] [Fintype Y] in
theorem diagonal (P : Op X) (Q : Op Y) :
    across (P ⊗ₖ P) (Q ⊗ₖ Q) = ((P ⊗ₖ Q) ⊗ₖ (P ⊗ₖ Q)) :=
  duplicate P Q

omit [Fintype X] [Fintype Y] in
theorem across_expand (U : Matrix X A ℂ) (V : Matrix Y C ℂ)
    (P : Op (A × A)) (Q : Op (C × C)) :
    across (expand (U ⊗ₖ U) P) (expand (V ⊗ₖ V) Q) =
      expand ((U ⊗ₖ V) ⊗ₖ (U ⊗ₖ V)) (across P Q) := by
  rw [across,← expand_pair,Spread.reorder _ _ _ (weave A C A C),duplicate]
  rfl

def exchangeBoth (A B C D : Type) [DecidableEq A] [DecidableEq B]
    [DecidableEq C] [DecidableEq D] :=
  across (flipGate (swapLeft A B)) (flipGate (swapLeft C D))

variable [DecidableEq A] [DecidableEq B] [DecidableEq C] [DecidableEq D]

omit [Fintype A] [Fintype B] [Fintype C] [Fintype D] in
theorem exchange_flip :
    exchangeBoth A B C D =
      flipGate (((weave _ _ _ _).trans
        ((swapLeft A B).prodCongr (swapLeft C D))).trans (weave _ _ _ _).symm) := by
  ext p q
  let e := weave (A × B) (C × D) (A × B) (C × D)
  let g := (swapLeft A B).prodCongr (swapLeft C D)
  change (if (g (e p)).1 = (e q).1 then (1 : ℂ) else 0) *
    (if (g (e p)).2 = (e q).2 then (1 : ℂ) else 0) =
    if e.symm (g (e p)) = q then 1 else 0
  have he : e.symm (g (e p)) = q ↔ (g (e p)).1 = (e q).1 ∧ (g (e p)).2 = (e q).2 :=
    e.symm_apply_eq.trans Prod.ext_iff
  simp only [he,ite_and]
  split_ifs <;> simp

end Slot.Hilbert

end Holant.Pauli

