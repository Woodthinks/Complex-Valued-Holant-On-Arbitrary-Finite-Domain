import Holant.ClassicalPresentCover

/-!
# Exact correspondence of live tuples and physical cuts

Every live cut spans precisely its parent block on the left. The
original marginal support ensures that every block occurs, so the
controlled cut has full occupancy on the original wire support.
-/

set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Slot.Array

open Change Conditional

theorem zero_reduced {I X : Type} [Fintype I] [DecidableEq I]
    {D : I → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    {s : Finset I} (A : Bundle D s X) : reduced 0 A = 0 := by
  have he : unfoldAt 0 A (Bundle.view D sᶜ) rfl = 0 := by ext; rfl
  rw [reduced,he,Matrix.zero_mul]

variable {H : Type} [Fintype H] [DecidableEq H] {B J : H → Type}
  [∀ t, Fintype (B t)] [∀ t, Nonempty (B t)] [∀ t, DecidableEq (B t)]
  [∀ t, Fintype (J t)] {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t)) (f : Config B → ℂ)
  (t : H) (i : (L t).I) (s : Finset (Positions L))
  (h : ∀ u, Sectors (E u)) (ht : (⟨t,i⟩ : Positions L) ∉ s)

include h ht

theorem table_inside (a : Config J) :
    E t (a t) * left (table L f t i s a) = left (table L f t i s a) := by
  have he := (shown L f t i s h ht a).supported (chart_iso ((L t).iso _) i)
  rw [Grid.position,chart_support,(L t).supp] at he
  exact he

theorem table_live (a : Config J)
    (hp : localKet L f a ≠ 0 →
      (reduced (localKet L f a) (Bundle.one (Row L a) ⟨t,i⟩)).PosDef) :
    table L f t i s a ≠ 0 ↔ localKet L f a ≠ 0 := by
  let W := shown L f t i s h ht a
  constructor
  · intro hn hz
    exact hn (W.zero (by rw [hz,zero_reduced]))
  intro hn
  apply W.nonzero (chart_iso ((L t).iso _) i)
  · rw [Change.first]
    exact hp hn
  rw [Grid.position,chart_support,(L t).supp]
  exact (h t).live _

theorem table_cover (hs : ∀ u, SupportOf (reduced f (Bundle.one B u)) (∑ j, E u j))
    (hp : ∀ a, localKet L f a ≠ 0 →
      (reduced (localKet L f a) (Bundle.one (Row L a) ⟨t,i⟩)).PosDef) :
    Covers (∑ j, E t j) (fun a => left (table L f t i s a)) := by
  refine ⟨(h t).sum_star,?_,?_⟩
  · intro a
    have ha := table_inside L f t i s h ht a
    rw [← ha,← Matrix.mul_assoc,(h t).sum_fix]
  intro Q hq
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨a,rfl,hn⟩ := Grid.covered (p := fun a : Config J => a t)
    (h t) rfl (project_cover h hs t) (fun a => project_inside h f a t) j
  have hl : localKet L f a ≠ 0 := by
    intro hz
    apply hn
    rw [← restore L f a,hz,Matrix.mulVec_zero,zero_reduced]
  have hh := (shown L f t i s h ht a).recover (chart_iso ((L t).iso _) i)
    (by rw [Change.first]; exact hp a hl) Q (hq a)
  rw [Grid.position,chart_support,(L t).supp] at hh
  exact hh

end Slot.Array

end Holant.Pauli

