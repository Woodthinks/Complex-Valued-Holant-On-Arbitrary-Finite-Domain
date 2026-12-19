import Holant.ChannelFlagRealRigid

/-!
# Triviality of a registered flag

Only first and second marginal identities over the residue field
are used. No positive inner product or compactness argument over
that field is needed. The joint array can have arbitrary signs.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Rigid

open Finset Module
open scoped Classical

variable {I K : Type} [Field K] [Fintype I] {X : I → Type} [∀ i, Fintype (X i)]

variable [DecidableEq I] [∀ i, DecidableEq (X i)]

def slice (i : I) (a : X i) := univ.filter (fun t : Word X => t i = a)

structure Flat (m : Word X → K) : Prop where
  mass : ∑ t, m t ≠ 0
  single : ∀ i, ∃ c : K, c ≠ 0 ∧ ∀ a : X i, ∑ t ∈ slice i a, m t = c
  pair : ∀ i j, i ≠ j → ∀ a : X i, ∃ c : K, ∀ b : X j,
    ∑ t ∈ (slice i a).filter (fun t => t j = b), m t = c

variable {m : Word X → K}

theorem Flat.other (h : Flat m) {i j : I} (hne : i ≠ j) (a : X i)
    (v : X j → K) (hv : ∑ b, v b = 0) :
    ∑ t ∈ slice i a, m t * v (t j) = 0 := by
  obtain ⟨c,hc⟩ := h.pair i j hne a
  rw [← sum_fiberwise_of_maps_to (g := fun t : Word X => t j)
    (t := univ) (fun _ _ => mem_univ _)]
  refine Eq.trans (sum_congr rfl (g := fun b => c * v b) fun b _ => ?_) ?_
  · rw [← hc b,sum_mul]
    exact sum_congr rfl fun t ht => by rw [(mem_filter.mp ht).2]
  rw [← mul_sum,hv,mul_zero]

theorem Flat.same (h : Flat m) (i : I) (a : X i)
    {z : Weights K X} (hz : Relations {t | m t ≠ 0} z)
    (t : Word X) (ht : m t ≠ 0) :
    z i a = ∑ j, z j (t j) := by
  obtain ⟨c,hc,h₀⟩ := h.single i
  apply mul_left_cancel₀ hc
  calc
    _ = ∑ r ∈ slice i a, m r * z i (r i) := by
      rw [← h₀ a,sum_mul]
      exact sum_congr rfl fun r hr => by rw [(mem_filter.mp hr).2]
    _ = ∑ j, ∑ r ∈ slice i a, m r * z j (r j) := by
      symm
      apply sum_eq_single_of_mem i (mem_univ i)
      exact fun j _ hj => h.other (Ne.symm hj) a _ (hz.1 j)
    _ = _ := by
      rw [sum_comm,← h₀ a,sum_mul]
      refine sum_congr rfl fun r _ => ?_
      rw [← mul_sum]
      by_cases hr : m r = 0
      · simp [hr]
      rw [hz.2 r hr t ht]

theorem Flat.trivial (h : Flat m)
    {w : Weights ℝ X} (hw : Relations {t | m t ≠ 0} w) : ∀ i a, w i a = 0 := by
  obtain ⟨t,_,ht⟩ := exists_ne_zero_of_sum_ne_zero h.mass
  refine real_of_field (K := K) (fun z hz i a => ?_) hw
  have hn : (Fintype.card (X i) : K) ≠ 0 := by
    obtain ⟨c,_,hc⟩ := h.single i
    have hsum := sum_fiberwise_of_maps_to (g := fun t : Word X => t i)
      (s := univ) (t := univ) (fun _ _ => mem_univ _) m
    change ∑ a, (∑ t ∈ slice i a, m t) = _ at hsum
    simp only [hc,sum_const,card_univ,nsmul_eq_mul] at hsum
    exact left_ne_zero_of_mul (hsum.trans_ne h.mass)
  apply mul_left_cancel₀ hn
  rw [mul_zero,← hz.1 i]
  have he (b) : z i b = z i a := (h.same i b hz t ht).trans (h.same i a hz t ht).symm
  rw [sum_congr rfl (g := fun _ => z i a) (fun b _ => he b),sum_const,card_univ,nsmul_eq_mul]

theorem dual_flat {f d : Word X → K} (h : Flat (fun t => d t * f t))
    {w : Weights ℝ X} (hw : ∀ i, ∑ a, w i a = 0) {b : ℝ}
    (hs : ∀ t, f t ≠ 0 → ∑ i, w i (t i) ≤ b)
    (hd : ∀ t, d t ≠ 0 → b ≤ ∑ i, w i (t i)) : ∀ i a, w i a = 0 := by
  refine h.trivial ⟨hw,fun r hr t ht => ?_⟩
  exact (le_antisymm (hs r (right_ne_zero_of_mul hr)) (hd r (left_ne_zero_of_mul hr))).trans
    (le_antisymm (hd t (left_ne_zero_of_mul ht)) (hs t (right_ne_zero_of_mul ht)))


end Rigid
end Holant.Channel.Filtration