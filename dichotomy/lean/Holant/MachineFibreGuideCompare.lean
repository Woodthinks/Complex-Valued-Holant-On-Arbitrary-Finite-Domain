import Holant.MachineFibreGuideMoves

/-! Gram comparison on physical starts and its propagation across
matched visits. Only a visit used by the guide must be pure. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed ClassicalSum.Cycle Change Route Assembly
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} (W : N.Selection)
  (f : ∀ u,Config (Local I (fun _ => D) u) → ℂ)


def guideConflict (x y : W.Point) : Prop :=
  ∃ (U : Placement C D (D × D)) (Q R M N : Op (D × D)) (A B : Route.Map (D × D) (D × D)),
    Both S (W.guidePlace x) U A B ∧ Transition.Step (W.guideBlock x) Q M A True ∧
      Transition.Step (W.guideBlock y) R N B False

variable {W f} (H : Pauli.Physical S) (hf : W.Flat f)
  (he : ∀ p,N.e p = Equiv.refl D)
  (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))

include H in
theorem guide_consistent {x z : W.Point} (bond : W.localBond f x z) : ¬W.guideConflict x x := by
  obtain ⟨v,a,c,h,i,j,pure,rfl,rfl⟩ := bond
  rintro ⟨_,_,_,_,_,_,_,both,first,second⟩
  refine both.contradiction H first second ?_
  change 1 < (W.firstSpace v i a).rank
  rw [firstSpace_rank,pow_two]
  exact pure.1.trans_le (Nat.le_mul_of_pos_right _ Fintype.card_pos)

include H hf he hs in
theorem guide_follow {x y z : W.Point} (same : W.guideFormal x = W.guideFormal y)
    (bond : W.localBond f x z) (agree : ¬W.guideConflict x y) :
    ∃ u,W.localBond f y u ∧ W.guideFormal z = W.guideFormal u := by
  obtain ⟨v,a,c,h,i,j,pure,rfl,rfl⟩ := bond
  obtain ⟨l,rfl⟩ := W.guideFormal_same _ _ same
  obtain ⟨b,eq,live⟩ := W.branch_at_label hs v i.1 l
  subst l
  change ¬ W.guideConflict (W.point v a i) (W.point v b i) at agree
  obtain ⟨r,_,ready⟩ := hf.ready v
  by_cases hb : (ready b live).Bond i j
  · exact ⟨W.point v b j,⟨v,b,r b,ready b live,i,j,hb,rfl,rfl⟩,rfl⟩
  · obtain ⟨M,L,A,B,both,first,second⟩ := guide_cross H hf he v a b i j h (ready b live) pure
    rw [propext (iff_false_intro hb)] at second
    exact (agree ⟨_,_,_,M,L,A,B,both,first,second⟩).elim

include H hf he in
theorem guide_back {x y z u : W.Point} (same : W.guideFormal x = W.guideFormal y)
    (endSame : W.guideFormal z = W.guideFormal u)
    (bond : W.localBond f x z) (other : W.localBond f y u)
    (conflict : W.guideConflict (W.peer z) (W.peer u)) : W.guideConflict x y := by
  obtain ⟨v,a,c,h,i,j,pure,rfl,rfl⟩ := bond
  obtain ⟨l,rfl⟩ := W.guideFormal_same _ _ same
  have hit : ∃ b : W.LabelsAt v,b i.1 = l ∧ ∃ (r : ℂ) (g : Ready (r • W.ketAt f v b))
      (k : W.Positions v),g.Bond i k ∧ W.point v b k = u := (W.localBond_at_point f _ _).mp other
  obtain ⟨b,eq,r,g,k,pair,target⟩ := hit
  subst l
  subst u
  have jk := W.guideFormal_positions a b j k endSame
  subst k
  obtain ⟨M,L,A,B,both,first,second⟩ := guide_cross H hf he v a b i j h g pure
  rw [propext (iff_true_intro pair)] at second
  obtain ⟨U,Q,R,M',N',A',B',common,left,right⟩ := conflict
  exact ⟨U,Q,R,M*M',L*N',A*A',B*B',both.append H common,
    by simpa only [and_self] using first.comp left,
    by have step := second.comp right; rw [true_and] at step; exact step⟩

end Holant.Pauli.Sites.Selection
