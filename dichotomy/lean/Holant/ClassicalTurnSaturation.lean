import Holant.ClassicalScanPhase

/-!
# Transfer of full label supports under invertible slot filters
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Pauli
namespace Slot.Array

open Matrix Channel Change Filtration.Positive Conditional
open scoped Classical MatrixOrder ComplexOrder

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  {f g : Config B → ℂ}

theorem group_change (a : Config J)
    (h : ProductChange (localKet L f a) (localKet L g a)) :
    ProductChange (groupedKet L f a) (groupedKet L g a) := by
  obtain ⟨U,V,c,hc,hv,e⟩ := h
  let lift := fun (M : ∀ i, Op (Row L a i)) (t : H) =>
    kron (X := (L t).T (a t)) (Y := (L t).T (a t)) (fun i => M ⟨t,i⟩)
  refine ⟨lift U,lift V,c,hc,fun t => ?_,?_⟩
  · unfold lift
    rw [kron_mul]
    simp only [hv,kron_one]
  ext y
  obtain ⟨x,rfl⟩ := (group L a).surjective y
  have hh := congrFun e x
  rw [flatten L a U] at hh
  simp only [Pi.smul_apply,Matrix.mulVec,dotProduct,Matrix.submatrix_apply] at hh ⊢
  refine hh.trans (congrArg (c • ·) ?_)
  exact Fintype.sum_equiv (group L a) _ _ (fun _ => rfl)

variable [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]

theorem Saturated.change (t : H) (h : Saturated E f t)
    (hc : ∀ a, ProductChange (localKet L f a) (localKet L g a)) :
    Saturated E g t := by
  intro a ha
  have hn : localKet L f a ≠ 0 := by
    intro he
    apply ha
    rw [← restore L g a,(hc a).zero he,Matrix.mulVec_zero]
  have hd := h.full L t a hn
  have hu : (reduced (groupedKet L g a) (Change.Bundle.one (Grouped L a) t)).PosDef := by
    apply Assembly.faithful (reduced_psd _ _)
    exact ((group_change L a (hc a)).rank _).trans (Matrix.rank_of_isUnit _ hd.isUnit)
  unfold branchSupport
  rw [powerAt_expand _ hu.posSemidef ((L t).iso _) (project_reduced E g a (K := Grouped L a)
    (fun u => (L u).V (a u)) (fun u => (L u).iso _) (fun u => (L u).supp _) t).symm,
    powerAt_zero hu,Channel.expand,Matrix.mul_one,(L t).supp]

end Slot.Array

end Holant.Pauli

