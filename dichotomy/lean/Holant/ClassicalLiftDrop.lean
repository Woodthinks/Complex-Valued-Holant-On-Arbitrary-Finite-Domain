import Holant.ClassicalLiftRead
import Holant.ClassicalPhysicalSpread

/-!
# Exposing a pair of physical positions
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

namespace Array

open Change Conditional Spread

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) (f : Config B → ℂ)
  (t : H) (i : (L t).I)
  (u : H) (j : (L u).I)
  (ht : (⟨t,i⟩ : Positions L) ∉ ({⟨u,j⟩} : Finset (Positions L)))
  (a : Config J)

def two : Op (B t × B u) :=
  let e := Equiv.prodComm (Config B) (B t)
  let w := Equiv.prodComm (B t) (B u)
  (drop u ((table L f t i {⟨u,j⟩} a).submatrix e e)).submatrix w w

def pairState :=
  reduced (localKet L f a) ((Change.Bundle.one (Row L a) (⟨u,j⟩ : Positions L)).add ⟨t,i⟩ ht)

def pairMultiplicity : ℂ :=
  multiplicity L t i {⟨u,j⟩} a * Fintype.card (rest (Grouped L a) u)

omit [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)] [∀ t, Fintype (J t)] in
theorem pair_positive : 0 < pairMultiplicity L t i u j a := by
  unfold pairMultiplicity multiplicity
  exact mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))
    (Nat.cast_pos.mpr Fintype.card_pos)

theorem two_eq (h : ∀ t, Sectors (E t)) :
    two L f t i u j a = pairMultiplicity L t i u j a •
      expose ((L t).position i (a t)) ((L u).position j (a u)) (pairState L f t i u j ht a) := by
  have he := (shown L f t i {⟨u,j⟩} h ht a).result
  simp only [shown] at he
  change table L f t i {⟨u,j⟩} a = multiplicity L t i {⟨u,j⟩} a •
      expose ((L t).position i (a t)) (rightView (chart L a) {⟨u,j⟩})
        (reduced (localKet L f a) ((Change.Bundle.view (Row L a) {⟨u,j⟩}).add ⟨t,i⟩ ht)) at he
  have hh := single_expose (chart L a) (⟨t,i⟩ : Positions L) ⟨u,j⟩
    ((L t).position i (a t)) (localKet L f a) ht
  erw [hh] at he
  unfold two
  dsimp only
  rw [he,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply]
  erw [expose_reverse ((L t).position i (a t)) (Slot.chart (chart L a) (⟨u,j⟩ : Positions L))
    (pairState L f t i u j ht a),drop_smul]
  unfold expose
  erw [drop_padded L a u j ((L t).position i (a t))]
  rw [smul_smul,Matrix.submatrix_smul,Pi.smul_apply,Pi.smul_apply]
  exact congrArg (pairMultiplicity L t i u j a • ·)
    (expose_reverse ((L u).position j (a u)) ((L t).position i (a t))
      ((pairState L f t i u j ht a).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)))

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ t, Placement C D (B t)}

theorem two_gate (k : Physical S) (h : ∀ w, Sectors (E w))
    (hc : ∀ w, ((P w).pair (P w)).Allows S (Register.control (E w) (E w)))
    (hg : ∀ w s, ((P w).pair (P w)).Allows S ((L w).gate s))
    (hf : Assembly.Available P S f) :
    ((Assembly.arena P).pair ((P t).pair (P u))).Allows S
      (Register.control (family E) (two L f t i u j)) := by
  have hm := Spread.table_gate (L := L) t k h hc hg hf i {⟨u,j⟩}
  have hr := repack (Conditional.swap (Assembly.arena P) (P t)) hm
  exact repack (Conditional.swap (P t) (P u)) (close (repack (Spread.align u P (P t)) hr))

end Array
end Slot

end Holant.Pauli

