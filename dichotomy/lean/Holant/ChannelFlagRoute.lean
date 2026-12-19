import Holant.ClassicalArrayTable

/-!
# From a grouped marginal to a single physical position

The two complementary assignment sets are identified by a bijection.
In particular a full marginal on an active physical sector is full on
every position before choices of the other local labels are forgotten.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Pauli.Conditional Holant.Pauli.Change
open Holant.Pauli.Slot Holant.Pauli.Slot.Array
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (J t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (f : Config B → ℂ) (a : Config J) (t : H) (i : (L t).I)

def route : Config (Row L a) ≃
    (L t).T (a t) i × rest ((L t).T (a t)) i × rest (Grouped L a) t :=
  (divide L a t).trans (((Slot.separate ((L t).T (a t)) i).prodCongr
    (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

def spectators : Change.Bundle (Row L a) ({(⟨t,i⟩ : Positions L)}ᶜ)
    (rest ((L t).T (a t)) i × rest (Grouped L a) t) where
  read x := (route L a t i x).2
  onto z := ⟨(route L a t i).symm (Classical.arbitrary _,z),by
    simp only [Equiv.apply_symm_apply]⟩
  eq x y := by
    rw [← (Change.Bundle.view (Row L a) ({(⟨t,i⟩ : Positions L)}ᶜ)).eq]
    exact Prod.ext_iff.trans (away L a t i x y).symm

def groupedKet : Config (Grouped L a) → ℂ :=
  (kron (X := B) (Y := Grouped L a) (fun u => (L u).V (a u)))ᴴ *ᵥ f

omit [∀ t, Fintype (J t)] in
theorem local_eq (x : Config (Row L a)) :
    localKet L f a x = groupedKet L f a (group L a x) := rfl

omit [∀ t, Fintype (J t)] in
theorem read_slot :
    reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩) =
      left ((reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t)).submatrix
        (Slot.separate ((L t).T (a t)) i).symm (Slot.separate ((L t).T (a t)) i).symm) := by
  let M := Change.Bundle.one (Row L a) (⟨t,i⟩ : Positions L)
  let R := spectators L a t i
  have e : M.split R rfl = route L a t i := by ext x <;> rfl
  ext x y
  rw [reduced_entry _ M R rfl,e,Fintype.sum_prod_type,left,Matrix.of_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Matrix.submatrix_apply,reduced_entry _ _ (Change.Bundle.view _ _) rfl]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [local_eq,local_eq]
  simp only [route,divide,Equiv.symm_trans_apply,Equiv.prodAssoc_symm_apply,
    Equiv.prodCongr_symm,Equiv.prodCongr_apply,Prod.map_apply,Equiv.apply_symm_apply]
  rfl

theorem positive_left {X Y : Type} [Fintype Y] [Nonempty Y] {A : Op (X × Y)}
    (ha : A.PosDef) : (left A).PosDef := by
  have e : left A = ∑ y : Y, A.submatrix (fun x => (x,y)) (fun x => (x,y)) := by
    ext x z
    rw [Matrix.sum_apply]
    rfl
  rw [e]
  exact Matrix.posDef_sum Finset.univ_nonempty fun y _ =>
    ha.submatrix (fun _ _ h => congrArg Prod.fst h)

omit [∀ t, Fintype (J t)] in
theorem full_slot (h : (reduced (groupedKet L f a) (Change.Bundle.one (Grouped L a) t)).PosDef) :
    (reduced (localKet L f a) (Change.Bundle.one (Row L a) ⟨t,i⟩)).PosDef := by
  rw [read_slot]
  exact positive_left (h.submatrix (Equiv.injective _))

end Positive
end Holant.Channel.Filtration