import Holant.ConnectedAlgebraic
import Holant.ConnectedMinimum
import Holant.PlacementCone

/-! The factorization holds in the frame of the given representative,
including its algebraic field of definition. The boundary transfer lemma
then reduces inclusion of output cones to a statement on finite shapes. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Many
open Cook.Directed Rank Interpolation

variable {D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
    {G H K : Instance F}

theorem Representative.cut [Nonempty D] (T : Representative G) (ht : T.val ≠ 0)
    (e : Color G ≃ Color H ⊕ Color K) (eq : network G = cutTensor e (network H) (network K)) :
    ∃ (R : Representative H) (S : Representative K),
      R.val ≠ 0 ∧ S.val ≠ 0 ∧ T.val = cutTensor e R.val S.val := by
  obtain ⟨P⟩ := representative_exists H
  obtain ⟨Q⟩ := representative_exists K
  obtain ⟨W, hw⟩ := cut_minimum e eq P Q
  obtain ⟨u,hu⟩ := W.unique T
  let v : Compact (Color H) D := fun a => u (e.symm (.inl a))
  let w : Compact (Color K) D := fun b => u (e.symm (.inr b))
  rw [hw,turn_cutTensor] at hu
  change cutTensor e (turn v P.val) (turn w Q.val) = T.val at hu
  have live := cutTensor_live e (hu.symm ▸ ht : cutTensor e (turn v P.val) (turn w Q.val) ≠ 0)
  have alg : Alg (cutTensor e (turn v P.val) (turn w Q.val)) := by
    rw [hu]
    exact T.algebraic
  have a := cut_alg_left e alg (turn_balanced Q.balanced w) live.2 (fun b => by
    rw [closure_value (turn_in_closure Q.limit w)]
    exact algebraic_cover K b)
  rw [cutTensor_swap] at alg
  have b := cut_alg_left _ alg (turn_balanced P.balanced v) live.1 (fun c => by
    rw [closure_value (turn_in_closure P.limit v)]
    exact algebraic_cover H c)
  obtain ⟨R,hR⟩ := P.turned v a
  obtain ⟨S,hS⟩ := Q.turned w b
  refine ⟨R,S,?_⟩
  rw [hR,hS]
  exact ⟨live.1,live.2,hu.symm⟩

omit [DecidableEq D] in
theorem allows_of_shapes {C A X : Type} [Fintype C] [DecidableEq C]
    [Fintype A] [DecidableEq A] [Fintype X]
    {L : Bundle C} {R : Bundle A} {S : Set (Gate L D)} {T : Set (Gate R D)}
    {P : Placement C D X} {Q : Placement A D X}
    (f : ∀ {M : Channel.Op X}, Shape S P.bundle (P.encode M) → Q.Allows T M)
    {M : Channel.Op X} (h : P.Allows S M) : Q.Allows T M := by
  have hc := P.decode_cone h
  rw [P.decode_encode] at hc
  apply Q.closed
  refine cone_mono ?_ hc
  rintro _ ⟨_,⟨N,hn,rfl⟩,rfl⟩
  apply subset_cone
  exact ⟨P.decode N, f (by rw [P.encode_decode]; exact hn), rfl⟩

end Holant.Many
