import Holant.ClassicalRoutePureBridge

/-! Every nonempty alternating pure path is represented by a nonzero
row of an actual physical schedule. Its coefficient is the original
product of slot matrices embedded at the two ends. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)]
  {N : Sites S I (fun _ => D)} {W : N.Selection}
  {f : ∀ u, Change.Config (Local I (fun _ => D) u) → ℂ}
  (H : Pauli.Physical S) (hf : W.Flat f) (he : ∀ p, N.e p = Equiv.refl D)
  {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}

abbrev formalAt (x : W.Point) : W.Formal := ⟨x.1,x.2.2⟩

abbrev sectorAt (x : W.Point) : (W.item (formalAt x).1).J := x.2.1

abbrev liftMap (M : Matrix (SpaceAt x) (SpaceAt y) ℂ) :=
  Holant.ClassicalSum.Cycle.Transition.C (W.embedded M) (W.embedded M)ᴴ

theorem Leap.scheduled (g : W.Leap f x y M) :
    ∃ s : Schedule W he (formalAt x) (formalAt y),
      (s.rows H hf).relation (sectorAt x) (sectorAt y) (W.liftMap M) := by
  have hM := g.proportional hf
  cases g with
  | pair v a c hr i j hb Q u =>
    have e := u.indices he
    subst y
    have law := transition_wire_pure hf he v a hr hb Q u
    have ht := W.embedded_step (x := W.point v a i)
      (y := ⟨N.σ (W.point v a j).1,(W.wireIndex he (W.point v a j).1).point
        (W.point v a j).2⟩) hM
    let s : Schedule W he (formalAt (W.point v a i))
        (formalAt ⟨N.σ (W.point v a j).1,(W.wireIndex he (W.point v a j).1).point
          (W.point v a j).2⟩) := .visit v i j hb.2.1.symm
    exact ⟨s,a,rfl,rfl,law,map_live ht⟩

theorem Travel.scheduled (g : W.Travel f x y M) :
    (x = y ∧ HEq M (1 : Op (SpaceAt x))) ∨
    ∃ s : Schedule W he (formalAt x) (formalAt y),
      (s.rows H hf).relation (sectorAt x) (sectorAt y) (W.liftMap M) := by
  induction g with
  | refl => exact .inl ⟨rfl,HEq.rfl⟩
  | cons h t ih =>
    obtain ⟨s,hs⟩ := h.scheduled H hf he
    rcases ih with ⟨rfl,h₀⟩|⟨s',hs'⟩
    · rw [eq_of_heq h₀,Matrix.mul_one]
      exact .inr ⟨s,hs⟩
    apply Or.inr
    refine ⟨.append s s',((s.rows H hf).append_relation (s'.rows H hf) H
      (W.edgeSectors_sectors _)).mpr ⟨_,_,_,hs,hs',?_⟩⟩
    have e := W.embedded_comp (h.proportional hf) (t.proportional hf)
    rw [liftMap,liftMap,liftMap,C_mul_C,← Matrix.conjTranspose_mul,e]

theorem leap_at (hf : W.Flat f)
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
    (x : W.Point) (hx : ¬W.hit f x) :
    ∃ y M, W.Leap f x y M := by
  obtain ⟨⟨u,i⟩,j,k⟩ := x
  obtain ⟨a,ha,hl⟩ := W.branch_at_label hs u i j
  let l : W.Positions u := ⟨i,k⟩
  have e : W.point u a l = ⟨⟨u,i⟩,j,k⟩ :=
    congrArg (fun b => (⟨⟨u,i⟩,b,k⟩ : W.Point)) ha
  obtain ⟨c,_,hc⟩ := hf.ready u
  let h := hc a hl
  have hb : ¬ h.Free l := fun hfree =>
    hx ((Oracle.Propagation.closed (W.starts f) (W.link f)).1 _
      ⟨u,a,c a,h,l,hfree,e.symm⟩)
  obtain ⟨m,hm⟩ := not_forall_not.mp hb
  obtain ⟨Q⟩ := hm.extract
  obtain ⟨y,T,hT⟩ := wire_exists (W.point u a m)
  rw [← e]
  exact ⟨y,_,.pair u a (c a) h l m hm Q hT⟩

theorem active_periodicCut (hf : W.Flat f)
    (hs : ∀ p, SupportOf (marginal I (fun _ => D) f p) (N.active p))
    (hr : W.Recurrent f) (x : W.Point) (hx : ¬W.hit f x) {scale : ℕ} (hscale : 0 < scale) :
    ∃ s : Schedule W he (formalAt x) (formalAt x),
      Nonempty (Route.Periodic S (W.edgePlacement (formalAt x)) (W.edgeSectors (formalAt x))
        (s.rows H hf).relation scale) := by
  obtain ⟨y,L,hL⟩ := leap_at hf hs x hx
  obtain ⟨s,hs'⟩ := hL.scheduled H hf he
  obtain ⟨T,hT⟩ := hr _ _ hx _ hL
  rcases hT.scheduled H hf he with ⟨rfl,_⟩|⟨t,_⟩
  · exact ⟨s,s.periodic H hf hs hscale⟩
  exact ⟨s.append t,(s.append t).periodic H hf hs hscale⟩

end Holant.Pauli.Sites.Selection
