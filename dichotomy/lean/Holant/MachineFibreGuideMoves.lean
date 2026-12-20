import Holant.ClassicalRouteBondPoint
import Holant.ClassicalRouteCut
import Holant.ClassicalFlowPeer

/-! A pair of visits with equal formal ends belongs to a common
physical family, including visits whose labels differ. -/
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

abbrev guideFormal (x : W.Point) : W.Formal := ⟨x.1,x.2.2⟩
abbrev guideBlock (x : W.Point) := W.edgeSectors (W.guideFormal x) x.2.1
abbrev guidePlace (x : W.Point) := W.edgePlacement (W.guideFormal x)

omit [DecidableEq D] in
theorem guideFormal_same (x y : W.Point) (same : W.guideFormal x = W.guideFormal y) :
    ∃ l : (W.item x.1).J,y = ⟨x.1,l,x.2.2⟩ := by
  rcases x with ⟨p,l,i⟩
  rcases y with ⟨q,k,j⟩
  change (⟨p,i⟩ : W.Formal) = ⟨q,j⟩ at same
  cases same
  exact ⟨k,rfl⟩

omit [DecidableEq D] in
theorem guideFormal_positions {v : V} (a b : W.LabelsAt v) (i j : W.Positions v)
    (eq : W.guideFormal (W.point v a i) = W.guideFormal (W.point v b j)) : i = j := by
  rcases i with ⟨i,r⟩
  rcases j with ⟨j,s⟩
  dsimp only [guideFormal,point] at eq
  cases eq
  rfl

variable {W f} (H : Pauli.Physical S) (hf : W.Flat f)
  (he : ∀ p, N.e p = Equiv.refl D)

omit [DecidableEq D] in
include he in
theorem guide_peer_block (x : W.Point) :
    W.guideBlock (W.peer x) = (W.guideBlock x)ᵀ := by
  obtain ⟨_,wire⟩ := W.to_peer x
  rw [← wire.indices he]
  exact (W.wireIndex he x.1).transfer x.2.2 x.2.1

include H hf he in
theorem guide_cross (v : V) (a b : W.LabelsAt v) (i j : W.Positions v)
    {c r : ℂ} (h : Ready (c • W.ketAt f v a)) (g : Ready (r • W.ketAt f v b))
    (pure : h.Bond i j) :
    let x := W.point v a i
    let y := W.point v b i
    let z := W.peer (W.point v a j)
    let u := W.peer (W.point v b j)
    ∃ M N A B,Both S (W.guidePlace x) (W.guidePlace z) A B ∧
      Transition.Step (W.guideBlock x) (W.guideBlock z) M A True ∧
      Transition.Step (W.guideBlock y) (W.guideBlock u) N B (g.Bond i j) := by
  dsimp only
  have ne := pure.2.1.symm
  obtain ⟨M,hm⟩ := W.transition_step i j a hf ne h
  obtain ⟨L,hl⟩ := W.transition_step i j b hf ne g
  rw [propext (iff_true_intro pure)] at hm
  refine ⟨M,L,W.transition f v i j a,W.transition f v i j b,?_,?_,?_⟩
  · obtain ⟨_,wire⟩ := W.to_peer (W.point v a j)
    rw [← wire.indices he]
    let T := W.visitRows H hf he v i j ne
    exact T.comparable (a:=T.a a) (b:=T.b a) (a':=T.a b) (b':=T.b b)
      ⟨a,rfl,rfl,rfl,map_live hm⟩ ⟨b,rfl,rfl,rfl,map_live hl⟩
  · rw [guide_peer_block he]
    exact hm
  · rw [guide_peer_block he]
    exact hl

end Holant.Pauli.Sites.Selection
