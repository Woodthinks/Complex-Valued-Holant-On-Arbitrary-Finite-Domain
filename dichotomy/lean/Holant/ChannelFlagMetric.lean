import Holant.ChannelFlagFrame

/-!
# Squared distances in the flag complex

Convexity of restricted volumes yields the strong convexity inequality
for squared distances. No analytic structure on the coefficient field is
used. Only the weights and the objective live over the real numbers.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

variable {x y z : Flag K V} {t : ℝ}

theorem Between.upper (h : Between x y z t) (ht : 0 ≤ t) (hu : t ≤ 1) (v : V) :
    z.ht v ≤ (1-t)*x.ht v + t*y.ht v := by
  obtain ⟨b,hx,hy,_,he⟩ := h
  refine by_coordinates z b _ ?_ fun i hi => ?_
  · have a := mul_le_mul_of_nonneg_left (x.zero.symm.trans_le (x.zero_le v)) (sub_nonneg.mpr hu)
    have d := mul_le_mul_of_nonneg_left (y.zero.symm.trans_le (y.zero_le v)) ht
    linarith
  · rw [he]
    exact add_le_add (mul_le_mul_of_nonneg_left (hx _ _ hi) (sub_nonneg.mpr hu))
      (mul_le_mul_of_nonneg_left (hy _ _ hi) ht)

variable [Finite V] [FiniteDimensional K V]

def squared (x y : Flag K V) := pairing x x + pairing y y - 2*pairing x y

theorem squared_comm (x y : Flag K V) : squared x y = squared y x := by
  rw [squared,squared,pairing_comm x y,add_comm]

theorem squared_eq [Fintype I] {b : Basis I K V} (hx : Adapted x b) (hy : Adapted y b) :
    squared x y = ∑ i, (x.ht (b i) - y.ht (b i)) ^ 2 := by
  rw [squared,pairing_eq hx hx,pairing_eq hy hy,pairing_eq hx hy,
    ← sum_add_distrib,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem squared_nonneg (x y : Flag K V) : 0 ≤ squared x y := by
  rw [squared_eq (first_common x y) (second_common x y)]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem squared_self (x : Flag K V) : squared x x = 0 := by
  rw [squared]
  ring

theorem squared_zero : squared x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_,by rintro rfl; exact squared_self _⟩
  rw [squared_eq (first_common x y) (second_common x y),sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _)] at h
  exact (first_common x y).unique (second_common x y)
    (fun i => sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (mem_univ i))))

theorem Between.volume_eq (h : Between x y z t) : volume z = (1-t)*volume x + t*volume y := by
  obtain ⟨b,hx,hy,hz,he⟩ := h
  rw [Filtration.volume_eq hx,Filtration.volume_eq hy,Filtration.volume_eq hz,
    mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => he i

theorem Between.energy (h : Between x y z t) :
    pairing z z = (1-t)*pairing x x + t*pairing y y - t*(1-t)*squared x y := by
  obtain ⟨b,hx,hy,hz,he⟩ := h
  rw [pairing_eq hx hx,pairing_eq hy hy,pairing_eq hz hz,squared_eq hx hy,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [he]
  ring

theorem Between.strong (h : Between x y z t) (ht : 0 ≤ t) (hu : t ≤ 1) (w : Flag K V) :
    squared z w ≤ (1-t)*squared x w + t*squared y w - t*(1-t)*squared x y := by
  have e := pairing_concave (h.upper ht hu) h.volume_eq w
  have en := h.energy
  unfold squared at en ⊢
  linarith

end Holant.Channel.Filtration
