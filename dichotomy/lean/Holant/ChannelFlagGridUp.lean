import Holant.ChannelFlagSurveys
import Holant.ChannelFlagSignedTransfer

/-!
# Pullback of fine presentations to a regular cover
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Regular

open Module Finset Fiber Controlled Physical
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


  (F : C → Format D)
variable {g : Physical.Group K C D} {w : C → D → ℝ} {f d : Input K D I}

variable {Γ : Type} [_root_.Group Γ] (σ : C × Bool → Γ)
    (S : Surveys pin F f d)

abbrev formats (Γ : Type) (j : Γ × C) := F j.2

def forgetSite (j : Site (formats F Γ)) : Site F := ⟨j.1.2,j.2⟩

def page (γ : Γ) (j : Site F) : Site (formats F Γ) := ⟨(γ,j.1),j.2⟩

def up : Surveys (pinUp pin σ) (formats F Γ) (copies Γ f) (copies Γ d) :=
  fun x => S x.2

abbrev Tiles := Piece (pinUp pin σ) (formats F Γ) (up pin F σ S)

def forgetPiece (t : Tiles pin F σ S) : Piece pin F S := ⟨t.1.2,t.2⟩

def copyPiece (γ : Γ) (t : Piece pin F S) : Tiles pin F σ S := ⟨(γ,t.1),t.2⟩

def items :=
  combined (pinUp pin σ) (formats F Γ) (up pin F σ S)

omit [Fintype D] [DecidableEq D] [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)] in
theorem sheet_at (v : W) (e : Site (here pin F v)) (j : Site (formats F Γ))
    (h : forgetSite F j = locate pin F v e) :
    ∃ γ, locate (pinUp pin σ) (formats F Γ) (γ,v) e = j := by
  let t := σ (pin ⟨v,e.1⟩)
  refine ⟨t⁻¹ * j.1.1,?_⟩
  exact (congrArg (fun a => page F a (locate pin F v e)) (mul_inv_cancel_left t j.1.1)).trans
    (congrArg (page F j.1.1) h.symm)

set_option maxHeartbeats 700000 in
omit [Fintype D] [∀ v,Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem projects :
    Link.Projects (forgetSite F (Γ := Γ)) (Link.Form.Occurs (combined pin F S))
      (Link.Form.Seeds (combined pin F S)) (Link.Form.Occurs (items pin F σ S))
      (Link.Form.Seeds (items pin F σ S)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j a b M h
    refine Link.Form.Occurs.rec (A := items pin F σ S)
      (motive := fun i j a b M _ =>
        Link.Form.Occurs (combined pin F S) (forgetSite F i) (forgetSite F j) a b M) ?_ h
    exact fun t r => Link.Form.Occurs.pair (A := combined pin F S) (forgetPiece pin F σ S t) r
  · rintro i ⟨t,r,h⟩
    obtain ⟨γ,hγ⟩ := sheet_at pin F σ t.1 (((S t.1).form t.2).reg r) i h.symm
    exact ⟨copyPiece pin F σ S γ t,r,hγ⟩
  · intro i j a b M h l hl
    cases h with
    | pair t r =>
      obtain ⟨γ,hγ⟩ := sheet_at pin F σ t.1 (((S t.1).form t.2).dst r) l hl
      subst l
      have ht := Link.Form.Occurs.pair (A := items pin F σ S) (copyPiece pin F σ S γ t) r
      exact ⟨_,_,_,_,rfl,ht⟩
  · intro i j a b M h k hk
    cases h with
    | pair t r =>
      obtain ⟨γ,hγ⟩ := sheet_at pin F σ t.1 (((S t.1).form t.2).src r) k hk
      subst k
      have ht := Link.Form.Occurs.pair (A := items pin F σ S) (copyPiece pin F σ S γ t) r
      exact ⟨_,_,_,_,rfl,ht⟩

omit [Fintype D] [∀ v,Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem budget_up {N : ℕ} (h : Link.Form.Budget (combined pin F S) N) :
    Link.Form.Budget (items pin F σ S) N := by
  have hp := projects pin F σ S
  rcases h with ⟨⟨s,hs⟩,hb⟩|hb
  · exact .inl ⟨⟨_,hp.oriented hs⟩,hp.limited hb⟩
  exact .inr (hp.signed hb)


end Regular

end Holant.Channel.Filtration
