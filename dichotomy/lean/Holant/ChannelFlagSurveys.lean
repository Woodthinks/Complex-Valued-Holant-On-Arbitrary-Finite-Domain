import Holant.ChannelFlagSurvey
import Holant.ChannelFlagProfiles

/-!
# Linking local presentations to the physical edges

Both incidences use the same carrier coordinates, with opposite
actions. The incidence map need not be injective at a vertex.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber Controlled
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


  (F : C → Format D)
variable {g : Group K C D} {w : C → D → ℝ} {f d : Input K D I}

abbrev here (v : W) (i : I v) := F (edge pin v i)

def locate (v : W) (j : Site (here pin F v)) : Site F := ⟨edge pin v j.1,j.2⟩

abbrev Surveys (F : C → Format D) (f d : Input K D I) :=
  ∀ v, Survey (here pin F v) (dual pin v) (f v) (d v)

def localFrameOf (B : SiteFrame F K) (v : W) : SiteFrame (here pin F v) K :=
  fun j => B (locate pin F v j)

def localChartOf (a : Charts F g w) (v : W) :
    Charts (here pin F v) (fun i => g (edge pin v i)) (fun i => w (edge pin v i)) :=
  fun i => a (edge pin v i)

omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem local_plain (B : SiteFrame F K) (v : W) :
    Fine.acts (dual pin v) false (localFrameOf pin F B v) =
      Local.plain (atVertex pin (joined F (restore F B)) v) := rfl

omit [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)] in
theorem local_dual (B : SiteFrame F K) (v : W) :
    Fine.acts (dual pin v) true (localFrameOf pin F B v) =
      Local.opposite (atVertex pin (joined F (restore F B)) v) := rfl

variable (S : Surveys pin F f d)

abbrev Piece := Σ v, (S v).T

def combined (x : Piece pin F S) : Link.Form K (Carrier F) :=
  Link.Form.place (locate pin F x.1) (X := Carrier F) ((S x.1).form x.2)

def shift (a : Charts F g w) (x : Piece pin F S) :=
  -((S x.1).fine x.2).offset (dual pin x.1) (localChartOf pin F a x.1)

theorem combined_test (a : Charts F g w) {B : SiteFrame F K}
    (h : Safe pin (Many.Local.act pin (joined F (restore F B)) f) (Charts.levels a))
    (t : Piece pin F S) (x : (combined pin F S t).Key)
    (h₀ : (combined pin F S t).primal B x ≠ 0) :
    (combined pin F S t).weight (Charts.level a) x ≤ shift pin F S a t := by
  have he := h t.1
  rw [← at_action,← local_plain] at he
  exact (S t.1).tested (localChartOf pin F a t.1) (B := localFrameOf pin F B t.1) he t.2 x h₀

theorem combined_opposite (a : Charts F g w) {B : SiteFrame F K}
    (h : ∀ v, Local.Safe
      (Local.action (Local.opposite (atVertex pin (joined F (restore F B)) v)) (d v))
      (-atWeight pin (Charts.levels a) v))
    (t : Piece pin F S) (x : (combined pin F S t).Key)
    (h₀ : (combined pin F S t).dual B x ≠ 0) :
    shift pin F S a t ≤ (combined pin F S t).weight (Charts.level a) x := by
  refine (S t.1).tested_dual (localChartOf pin F a t.1)
    (B := localFrameOf pin F B t.1) ?_ t.2 x h₀
  intro r hr
  have he := h t.1 r hr
  rw [Local.value] at he
  simp only [Pi.neg_apply,sum_neg_distrib,neg_nonpos] at he
  exact he

theorem combined_fixed (a : Charts F g w) {B : SiteFrame F K}
    (h : ∀ t x, (combined pin F S t).primal B x ≠ 0 →
      (combined pin F S t).weight (Charts.level a) x = shift pin F S a t) :
    Fixed pin (Many.Local.act pin (joined F (restore F B)) f) (Charts.levels a) := by
  intro v
  rw [← at_action,← local_plain]
  exact (S v).solved (localChartOf pin F a v) (B := localFrameOf pin F B v)
    (fun t => h ⟨v,t⟩)


end Physical

end Holant.Channel.Filtration