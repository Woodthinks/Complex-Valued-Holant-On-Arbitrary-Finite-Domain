import Holant.ChannelFlagCenter

/-!
# Cancellation of block means

Equality of edge marginals cancels the scalar part of every weight.
Strictly positive mass on every supported weight tuple turns total
cancellation into pointwise equality.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Physical

open Module Finset Fiber
open scoped Classical

variable {K D C W : Type} {I : W → Type} [Field K] [Fintype D] [DecidableEq D]
  [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  (pin : (Σ v, I v) ≃ C × Bool) (p : C → D → D)


variable [Fintype W] [Fintype C]

variable {f : Input K D I} {w : C → D → ℝ}

omit [DecidableEq D] [Fintype C] in
theorem MatchedFlow.active_pack (μ : MatchedFlow pin p f) :
    pack pin f ≠ 0 := by
  have hex (v : W) : ∃ r, f v r ≠ 0 := by
    obtain ⟨t,_,hn⟩ := exists_ne_zero_of_sum_ne_zero ((μ.total v).trans_ne one_ne_zero)
    obtain ⟨r,hr,_⟩ := (μ.positive v t).mp ((μ.nonneg v t).lt_of_ne hn.symm)
    exact ⟨r,hr⟩
  choose r hr using hex
  refine Function.ne_iff.mpr ⟨(layout pin D).symm r,?_⟩
  simp only [pack,Equiv.apply_symm_apply,Pi.zero_apply]
  exact prod_ne_zero_iff.mpr fun v _ => hr v

omit [DecidableEq D] [Fintype C] in
theorem MatchedFlow.cancel (μ : MatchedFlow pin p f) (z : C → D → ℝ) {h : W → ℝ}
    (hs : ∑ v, h v ≤ 0)
    (bound : ∀ v t, Supported pin p f v t → degree pin z v t ≤ h v) :
    ∑ v, h v = 0 ∧ ∀ v t, Supported pin p f v t → degree pin z v t = h v := by
  let b (v : W) (t : I v → D) := μ.mass v t * (h v - degree pin z v t)
  have e : ∑ v, ∑ t, b v t = ∑ v, h v := by
    simp only [b,mul_sub,sum_sub_distrib,← sum_mul,μ.total,one_mul,μ.balance,sub_zero]
  have hb (v : W) (t : I v → D) : 0 ≤ b v t := by
    rcases (μ.nonneg v t).eq_or_lt with eq | lt
    · simp [b,← eq]
    exact mul_nonneg lt.le (sub_nonneg.mpr (bound v t ((μ.positive v t).mp lt)))
  have hv (v : W) : 0 ≤ ∑ t, b v t := sum_nonneg fun t _ => hb v t
  have h₀ := le_antisymm (e.le.trans hs) (sum_nonneg fun v _ => hv v)
  refine ⟨e.symm.trans h₀,fun v t ht => ?_⟩
  have h₁ := (sum_eq_zero_iff_of_nonneg (fun v _ => hv v)).mp h₀ v (mem_univ _)
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun t _ => hb v t)).mp h₁ t (mem_univ _)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left ((μ.positive v t).mpr ht).ne')).symm

omit [Fintype C] in
theorem MatchedFlow.means (μ : MatchedFlow pin p f) (hm : Semistable pin p f)
    {g : Group K C D} (hg : Respects p g)
    {h : W → ℝ} (hs : ∑ v, h v ≤ 0) (hv : Peaks pin (Many.Local.act pin g f) w h) :
    ∑ v, h v = 0 ∧
      ∀ v t, Supported pin p f v t → degree pin (blockMean p w) v t = h v := by
  refine μ.cancel pin p (blockMean p w) hs (fun v t ht => ?_)
  obtain ⟨r,rfl,hr,he⟩ := hm g hg _ (centered p w) v t ht
  rw [degree_center] at he
  exact (sub_nonneg.mp he).trans ((hv v).2 r hr)


theorem MatchedFlow.blocks [DecidableEq C] (μ : MatchedFlow pin p f)
    (hm : Semistable pin p f) (ht : TraceSplits pin p f) :
    Packed.BlockSplits p (pack pin f) := by
  intro g hg w hs
  have hn : pack pin (Many.Local.act pin g f) ≠ 0 := by
    rw [pack_act]
    exact Packed.act_ne g (μ.active_pack pin p)
  rw [← pack_act] at hs ⊢
  obtain ⟨h,hv,hs'⟩ := peak_exists pin hn hs
  obtain ⟨he,hdeg⟩ := μ.means pin p hm hg hs' hv
  have hs₀ : Safe pin (Many.Local.act pin g f) (centerWithin p w) := by
    intro v r hr
    rw [degree_center,hdeg _ _ (support_act pin p hg hr)]
    exact sub_nonpos.mpr ((hv v).2 r hr)
  obtain ⟨a,ha,hw,hf⟩ := ht g hg _ (centered p w) hs₀
  refine ⟨a,ha,recover_filtered p ha hw,?_⟩
  rw [← pack_act]
  intro x hx
  rw [sum_weight pin]
  refine Eq.trans (sum_congr rfl fun v _ => ?_) he
  have hr : Many.Local.act pin a (Many.Local.act pin g f) v (layout pin D x v) ≠ 0 :=
    fun e => hx (prod_eq_zero (mem_univ v) e)
  have e := hf v _ hr
  rw [degree_center,hdeg _ _ (support_down pin p hg (support_act pin p ha hr))] at e
  exact sub_eq_zero.mp e


end Physical

end Holant.Channel.Filtration