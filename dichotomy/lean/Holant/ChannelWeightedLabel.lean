import Holant.ChannelCommon

/-!
# A common label on a weighted reference wire

The reference wire returns once through an indistinguishability class.
Its trace contributes the sum of the sector dimensions in that class.
The same finite collection of auxiliary tests works for every input.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Common

variable {R I K : Type} [Field R] [Fintype I] [CharZero R]

theorem fix_weighted_label (v : K → I → R) (n : I → ℕ) (hn : ∀ i, 0 < n i) (i : I) :
    ∃ (s : Finset (List K)) (c : List K → R), ∀ x : K,
      v x i = ∑ w ∈ s, c w * ∑ j, (n j : R) * test v w j * v x j := by
  classical
  obtain ⟨f,hf,hi,hs⟩ := select v i Finset.univ
  let t := Finset.univ.filter (Same v i)
  have ht : t.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩⟩
  have hp : (∑ j ∈ t, (n j : R)) ≠ 0 := by
    rw [← Nat.cast_sum]
    exact Nat.cast_ne_zero.mpr (Finset.sum_pos (fun j _ => hn j) ht).ne'
  have he (x : K) : ∑ j, (n j : R) * f j * v x j = (∑ j ∈ t, (n j : R)) * v x i := by
    calc
      _ = ∑ j ∈ t, (n j : R) * f j * v x j := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
        have h : ¬Same v i j := fun he => hnot (Finset.mem_filter.mpr ⟨hj,he⟩)
        rw [hs j hj h,mul_zero,zero_mul]
      _ = ∑ j ∈ t, (n j : R) * v x i := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h := (Finset.mem_filter.mp hj).2
        rw [← same_eval v hf h,hi,mul_one,h x]
      _ = _ := (Finset.sum_mul ..).symm
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  refine ⟨c.support,fun w => (∑ j ∈ t, (n j : R))⁻¹ * c w,fun x => ?_⟩
  calc
    _ = (∑ j ∈ t, (n j : R))⁻¹ * ∑ j, (n j : R) * f j * v x j :=
      by rw [he,inv_mul_cancel_left₀ hp]
    _ = _ := by
      rw [← hc]
      simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_mul,
        Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Holant.Channel.Common