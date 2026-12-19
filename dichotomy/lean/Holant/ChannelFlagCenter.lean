import Holant.ChannelFlagMatchedFlow
import Holant.ChannelFlagStrong

/-!
# Removing scalar weights from a local filtration

Subtract the mean height separately on each block. This operation
preserves triangularity of blockwise changes of basis. On a local
weight tuple its contribution is the scalar degree of that tuple.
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



def Centered (w : C → D → ℝ) : Prop :=
  ∀ c t, ∑ i ∈ univ.filter (fun i => p c i = t), w c i = 0

def blockMean (w : C → D → ℝ) (c : C) (t : D) : ℝ :=
  let s := univ.filter (fun i => p c i = t)
  (∑ i ∈ s, w c i) / s.card

def centerWithin (w : C → D → ℝ) (c : C) (i : D) : ℝ :=
  w c i - blockMean p w c (p c i)

theorem centered (w : C → D → ℝ) : Centered p (centerWithin p w) := by
  intro c t
  let s := univ.filter (fun i => p c i = t)
  have e : ∑ i ∈ s, centerWithin p w c i = ∑ i ∈ s, (w c i - blockMean p w c t) := by
    refine sum_congr rfl fun i hi => ?_
    rw [centerWithin,(mem_filter.mp hi).2]
  change ∑ i ∈ s, centerWithin p w c i = 0
  rw [e,sum_sub_distrib,sum_const,nsmul_eq_mul]
  by_cases h : s.card = 0
  · rw [h,Nat.cast_zero,zero_mul,sub_zero,card_eq_zero.mp h,sum_empty]
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast h
  change (∑ i ∈ s, w c i) - s.card * ((∑ i ∈ s, w c i) / s.card) = 0
  rw [mul_div_cancel₀ _ hn,sub_self]

omit [∀ v, DecidableEq (I v)] in
theorem degree_center (w : C → D → ℝ) (v : W) (r : I v → D) :
    degree pin (centerWithin p w) v r =
      degree pin w v r - degree pin (blockMean p w) v (kind pin p v r) := by
  unfold degree
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases dual pin v i <;> simp [signed,centerWithin,kind]
  ring

theorem recover_filtered {w : C → D → ℝ} {a : Group K C D} (ha : Respects p a)
    (hf : Packed.Filtered (centerWithin p w) (centerWithin p w) a) :
    Packed.Filtered w w a := by
  intro c
  constructor <;> intro i j h
  · have k := (hf c).1 i j h
    rw [centerWithin,centerWithin,(ha c).1 i j h] at k
    exact (sub_le_sub_iff_right _).mp k
  · have k := (hf c).2 i j h
    rw [centerWithin,centerWithin,(ha c).2 i j h] at k
    exact (sub_le_sub_iff_right _).mp k

/-- Semistability of each nonempty tuple under blockwise determinant-one filtrations. -/
def Semistable (f : Input K D I) : Prop :=
  ∀ g : Group K C D, Respects p g → ∀ w, Centered p w →
    ∀ v t, Supported pin p f v t →
      ∃ r, kind pin p v r = t ∧ Many.Local.act pin g f v r ≠ 0 ∧ 0 ≤ degree pin w v r

/-- Simultaneous splitting restricted to determinant-one filtrations. -/
def TraceSplits (f : Input K D I) : Prop :=
  ∀ g : Group K C D, Respects p g → ∀ w, Centered p w →
    Safe pin (Many.Local.act pin g f) w →
      ∃ a : Group K C D, Respects p a ∧ Packed.Filtered w w a ∧
        Fixed pin (Many.Local.act pin a (Many.Local.act pin g f)) w


end Physical

end Holant.Channel.Filtration