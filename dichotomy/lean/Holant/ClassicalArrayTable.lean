import Holant.ClassicalSpreadReveal

/-!
# The cut table at a physical vertex

The original vertex ket, two controlled exchanges, the equal-label
register, and partial traces give the physical presentation required
by the slot criterion. All rows use the same physical wire types.
-/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot

namespace Array

open Change Conditional Spread

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) (f : Config B → ℂ)
  (t : H) (i : (L t).I) (s : Finset (Positions L))

def localKet (a : Config J) := (chart L a)ᴴ *ᵥ f

def joint (a : Config J) :=
  state ((grid L).gate {(⟨t,i⟩ : Positions L)}) ((grid L).gate s)
    (family E a) (vecMulVec (project E f a) (star (project E f a)))

def table (a : Config J) := drop t (joint L f t i s a)

omit [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)] [∀ t, Fintype (J t)] in
theorem restore (a : Config J) : chart L a *ᵥ localKet L f a = project E f a := by
  have hh : chart L a * (chart L a)ᴴ = family E a := (grid L).supp a
  rw [localKet,Matrix.mulVec_mulVec,hh]
  rfl

def multiplicity (a : Config J) : ℂ :=
  Fintype.card ((L t).T (a t) i × Slice (Row L a) s) *
    (Fintype.card (rest (Grouped L a) t) : ℂ)

omit [∀ t, DecidableEq (B t)] [∀ t, Nonempty (B t)] [∀ t, Fintype (J t)] in
theorem strict (a : Config J) : 0 < multiplicity L t i s a := by
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)

def shown (h : ∀ u, Sectors (E u)) (ht : (⟨t,i⟩ : Positions L) ∉ s) (a : Config J) :
    Presentation ((L t).position i (a t))
      (reduced (localKet L f a) ((Bundle.view (Row L a) s).add ⟨t,i⟩ ht))
      (table L f t i s a) where
  D := Slice (Row L a) sᶜ
  V := rightView (chart L a) s
  iso := right_iso ((grid L).iso a) s
  c := multiplicity L t i s a
  pos := strict L t i s a
  result := by
    have he : vecMulVec (project E f a) (star (project E f a)) =
        expand (chart L a) (vecMulVec (localKet L f a) (star (localKet L f a))) := by
      rw [expand,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,restore]
    have hg := reveal (grid L) a (family_sectors h) ht (localKet L f a)
    rw [table,joint,he]
    erw [hg,drop_smul]
    erw [drop_padded L a t i (rightView (chart L a) s)
      (reduced (localKet L f a) ((Bundle.view (Row L a) s).add ⟨t,i⟩ ht)),smul_smul]
    rfl

end Array

end Slot

end Holant.Pauli

