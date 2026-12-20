import Holant.SealGadgetTrace

/-! A single occurrence of the packed gate with equal entry and exit
matchings traces each internal color and leaves two ordered spots. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many.SealPorts
open Cook.Directed

variable {E C D : Type} [DecidableEq C] (q : E ⊕ Bool ≃ C)

private abbrev exposed :=
  ((spot Unit (q (.inr false),false)).pair (spot Unit (q (.inr true),false))).bundle

private def readPair (x : State (exposed q) D) : D × D :=
  (x (q (.inr false)) (.inl ⟨(),rfl⟩), x (q (.inr true)) (.inr ⟨(),rfl⟩))

variable [Fintype E] [DecidableEq E]

private def internal : Bundle C where
  port c := {e : E // q (.inl e) = c}

/-- Each slot is either one internal color or one of the two exposed spots. -/
private def slotIndex (c : C) :
    (internal q).port c ⊕ (exposed q).port c ≃ {a : E ⊕ Bool // q a = c} where
  toFun
    | .inl ⟨e,h⟩ => ⟨.inl e,h⟩
    | .inr (.inl ⟨_,h⟩) => ⟨.inr false,h⟩
    | .inr (.inr ⟨_,h⟩) => ⟨.inr true,h⟩
  invFun
    | ⟨.inl e,h⟩ => .inl ⟨e,h⟩
    | ⟨.inr false,h⟩ => .inr (.inl ⟨(),h⟩)
    | ⟨.inr true,h⟩ => .inr (.inr ⟨(),h⟩)
  left_inv := by rintro (⟨e,h⟩ | ⟨⟨⟩,h⟩ | ⟨⟨⟩,h⟩) <;> rfl
  right_inv := by rintro ⟨e | (_|_),h⟩ <;> rfl

private def matching (c : C) :
    Unit × (root C).port c ≃ (internal q).port c ⊕ (exposed q).port c where
  toFun _ := (slotIndex q c).symm ⟨q.symm c,q.apply_symm_apply c⟩
  invFun _ := ((),())
  left_inv _ := rfl
  right_inv j := by
    apply (slotIndex q c).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply q.injective
    exact (q.apply_symm_apply c).trans (slotIndex q c j).property.symm

private theorem matching_at (c : C) (j : (internal q).port c ⊕ (exposed q).port c) :
    matching q c ((),()) = j :=
  (matching q c).apply_symm_apply j

private def latent : State (internal q) D ≃ (E → D) where
  toFun z e := z (q (.inl e)) ⟨e,rfl⟩
  invFun a _ p := a p.val
  left_inv := by
    intro z
    funext c p
    obtain ⟨e,h⟩ := p
    subst c
    rfl
  right_inv _ := rfl

private theorem coordinates (z : State (internal q) D) (x : State (exposed q) D) :
    line (Block.coordinates (A := root C) (matching q) z x ()) =
      assemble q (latent q z) (readPair q x) := by
  funext c
  change Sum.elim (z c) (x c) (matching q c ((),())) = _
  obtain ⟨u,rfl⟩ := q.surjective c
  unfold assemble
  rw [Equiv.symm_apply_apply]
  rcases u with e | (_|_)
  · rw [matching_at q _ (.inl ⟨e,rfl⟩)]
    rfl
  · rw [matching_at q _ (.inr (.inl ⟨(),rfl⟩))]
    rfl
  · rw [matching_at q _ (.inr (.inr ⟨(),rfl⟩))]
    rfl

private def block (T : Op C D) : Block (root C) (exposed q) (internal q) Unit (Gate (root C) D) where
  label _ := physical T
  entry := matching q
  exit := matching q

variable [Fintype C] [Fintype D] [DecidableEq D]

theorem allows_close (T : Op C D) :
    ((spot D (boundaryColors q false,false)).pair (spot D (boundaryColors q true,false))).Allows
      (start T) (closeInternal q T) := by
  apply Shape.openCone
  refine ⟨Unit,inferInstance,internal q,block q T,fun _ => start_gate T,?_⟩
  ext x y
  change (∑ z : State (internal q) D, ∏ w : Unit,
    T (line (Block.coordinates (A := root C) (matching q) z x w))
      (line (Block.coordinates (A := root C) (matching q) z y w))) =
    ∑ z : E → D, T (assemble q z (readPair q x)) (assemble q z (readPair q y))
  refine Fintype.sum_equiv (latent q) _ _ fun z => ?_
  rw [Fintype.prod_unique]
  exact congrArg₂ (fun u v => T u v) (coordinates q z x) (coordinates q z y)

end Holant.Many.SealPorts
