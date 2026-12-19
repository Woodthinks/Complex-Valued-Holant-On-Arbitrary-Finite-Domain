import Holant.WeightStrong
import Holant.WeightPrice

/-!
# Simultaneous choice of the optimal face and a positive flow on it

Rational adjustments keep valuations rational. Real exponential
families are used to enforce every marginal, including the tests not
present in the rational adjustment problem.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

variable [Fintype J] {l r : J → X → Prop} {p : X → ℝ}
    {U : Submodule ℚ (X → ℚ)} {V : Submodule ℝ (X → ℝ)}

structure Optimal (l r : J → X → Prop) (U : Submodule ℚ (X → ℚ))
    (s t : X → ℚ) (k : ℚ) (m : X → ℝ) : Prop where
  move : t ∈ U
  prices : ∀ x, k ≤ s x + t x
  nonneg : ∀ x, 0 ≤ m x
  active : ∀ x, s x + t x = k ↔ 0 < m x
  mass : 0 < ∑ x, m x
  balance : balanced (extend U) m
  equal : ∀ i, Weight.mass (l i) m = Weight.mass (r i) m

theorem Compatible.optimal [Nonempty X] (h : Compatible l r p (extend U) V)
    (hb : balanced (extend U) p) (hc : (1 : X → ℝ) ∈ V)
    (s : X → ℚ) (hs : lift s ∈ V) :
    ∃ (t : X → ℚ) (k : ℚ) (m : X → ℝ), Optimal l r U s t k m := by
  obtain ⟨t,q,k,hq⟩ := saddle s (no_gain (U := U) h.positive hb)
  have hv := shifted_in hs (h.incl (lift_mem hq.price)) hc k
  have hq' : balanced (extend U) (lift q) := lift_balance hq.balance
  have hn (i) : 0 ≤ lift q i := Rat.cast_nonneg.mpr (hq.mass.1 i)
  obtain ⟨m,hm,he,hm',ht⟩ := h.strong hq.slack_lift hv hn hq.active_lift hq'
  refine ⟨t,k,m,hq.price,hq.slack,hm,?_,?_,?_,hm'⟩
  · intro x
    simpa only [lift,shifted,Rat.cast_eq_zero,sub_eq_zero] using he x
  · have htotal := ht 1 hc
    rw [dotProduct_one,dotProduct_one] at htotal
    rw [htotal]
    have hp := hq.mass.2
    rw [dotProduct_one] at hp
    simpa [lift] using (Rat.cast_pos (K := ℝ)).mpr hp
  intro v hvm
  exact (ht _ (h.incl hvm)).trans (hq' _ hvm)

end Holant.Weight
