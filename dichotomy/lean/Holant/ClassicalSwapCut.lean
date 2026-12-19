import Holant.ClassicalExchange
import Holant.ClassicalPrimeSites

/-!
# A simultaneous physical splitter at every cut

Fix one position and one list of other positions. A single available
gate exchanges the shared factor in every parent sector. The intrinsic
chart describes the effect at every choice of remaining labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Center

open Conditional MatchedSpace Change Assembly

variable {I : Type} [Fintype I] [DecidableEq I] {B J : I → Type}
  [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)] [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (B i)]
  {E : ∀ i, J i → Op (B i)} {f : Config B → ℂ} {s : Finset I} {t : I}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {P : ∀ i, Placement C D (B i)}
  {W : ∀ i, Op (B i)}

theorem split_cut (H : Physical S) (hf : Available P S f)
    (h : ∀ i, Finest S (P i) (W i) (E i))
    (hs : ∀ i, SupportOf (reduced f (Change.Bundle.one B i)) (W i))
    (hne : W t ≠ 0) (ht : t ∉ s) :
    ∃ T : LocalCut P S E f ht, ((P t).pair (P t)).Allows S (exchangeGate T.M) := by
  obtain ⟨T⟩ := simultaneous H hf h hs hne ht
  obtain ⟨M,hr,hg,hv⟩ := realized H.adjoint T.gate ⟨T.M,rfl⟩
  have he : M.rho = T.c • retain (family E) (cuts E f ht) := hr.trans T.rho
  have hsec (j : I) := (h j).1.sectors
  have hp (a : Config J) : (cuts E f ht a).PosSemidef := reduced_psd _ _
  have hl (a : Config J) : Channel.left (cuts E f ht a) =
      reduced (project E f a) (Change.Bundle.one B t) := Change.first _ _
  have hk (a : Config J) : E t (a t) * Channel.left (cuts E f ht a) =
      Channel.left (cuts E f ht a) := by
    rw [hl,project_inside hsec]
  have hsup : SupportOf (Channel.left M.rho) (W t) := by
    have hw : ∑ j, block T.M j = W t := by
      simp only [← T.parent]
      rw [Equiv.sum_comp T.e,(h t).1.total]
    rw [hr,← hw]
    exact sector_support T.M
  have hc (j : J t) : Compatible M.rho (E t j) := by
    rw [he]
    exact scale_compatible (compatible (parent := fun a : Config J => a t)
      (family_sectors hsec) (hsec t) hp hk j) T.c
  obtain ⟨e,hb⟩ := same_center (h t) hsup hc hg
  refine ⟨⟨M,T.c,T.live,he,e,hb,hr.symm ▸ T.gate,?_⟩,hv⟩
  intro a ha
  apply common_space (family_sectors hsec) T.live he a (e.symm (a t)) (hp a)
  · rw [← hb,Equiv.apply_symm_apply,hk]
  rw [hl]
  exact nonzero_marginal _ ha

end Center

end Holant.Pauli

