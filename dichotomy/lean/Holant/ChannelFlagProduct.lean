import Holant.ChannelFlagMean

/-!
# Rounding a local tuple of flags

Projection onto a closed region that is convex in common bases decreases
every squared distance to the region by at least the squared displacement.
As a result a feasible law has feasible coordinatewise barycenters.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K I J : Type} [Field K] {V : J → Type}
  [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)]

abbrev Tuple (K : Type) [Field K] (V : J → Type) [∀ j, AddCommGroup (V j)]
    [∀ j, Module K (V j)] := ∀ j, Flag K (V j)

structure Region (C : Set (Tuple K V)) : Prop where
  closed : IsClosed C
  stable : ∀ {x y z : Tuple K V} {t : ℝ}, x ∈ C → y ∈ C → 0 ≤ t → t ≤ 1 →
    (∀ j, Between (x j) (y j) (z j) t) → z ∈ C

variable [∀ j, Finite (V j)] [∀ j, FiniteDimensional K (V j)] [Fintype J]
  {C : Set (Tuple K V)}

def distSq (x y : Tuple K V) := ∑ j, squared (x j) (y j)

theorem distSq_nonneg (x y : Tuple K V) : 0 ≤ distSq x y :=
  Finset.sum_nonneg (fun j _ => squared_nonneg (x j) (y j))

theorem distSq_comm (x y : Tuple K V) : distSq x y = distSq y x :=
  Finset.sum_congr rfl (fun j _ => squared_comm (x j) (y j))

theorem distSq_zero {x y : Tuple K V} (h : distSq x y = 0) : x = y := by
  rw [distSq,sum_eq_zero_iff_of_nonneg (fun j _ => squared_nonneg (x j) (y j))] at h
  exact funext fun j => squared_zero.mp (h j (mem_univ j))

theorem Region.project (hc : Region C) (he : C.Nonempty) (w : Tuple K V) :
    ∃ z ∈ C, ∀ y ∈ C, distSq z w + distSq z y ≤ distSq w y := by
  have h : Continuous (fun x => distSq x w) := continuous_finsetSum _ fun j _ =>
    (continuous_squared (w j)).comp (continuous_apply _)
  obtain ⟨z,hz,hh⟩ := hc.closed.isCompact.exists_isMinOn he h.continuousOn
  refine ⟨z,hz,fun y hy => ?_⟩
  rw [distSq_comm w y]
  refine bound_at_minimum (hh hy) fun t ht hu => ?_
  let a := fun j => segment (z j) (y j) ht.le hu
  have ha : ∀ j, Between (z j) (y j) (a j) t := fun _ => segment_between _ _ _ _
  have h₁ := hh (hc.stable hz hy ht.le hu ha)
  refine le_trans h₁ ?_
  unfold distSq
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact Finset.sum_le_sum (fun j _ => (ha j).strong ht.le hu _)

namespace Law

variable [Fintype I] (p : Law I) (x : I → Tuple K V)

omit [Fintype J] in
def centers : Tuple K V := fun j => p.center (fun i => x i j)

theorem centers_least (z : Tuple K V) :
    p.avg (fun i => distSq (p.centers x) (x i)) ≤ p.avg (fun i => distSq z (x i)) := by
  simp only [distSq,p.sum]
  exact Finset.sum_le_sum fun j _ => p.least (fun i => x i j) (z j)

omit [Fintype J] in
theorem some_mass : ∃ i, 0 < p.mass i := by
  by_contra! he
  have h := Finset.sum_nonpos (s := univ) (fun i _ => he i)
  rw [p.total] at h
  exact one_pos.not_ge h

theorem centers_mem (hc : Region C) (hx : ∀ i, 0 < p.mass i → x i ∈ C) :
    p.centers x ∈ C := by
  obtain ⟨i,hi⟩ := p.some_mass
  obtain ⟨z,hz,he⟩ := hc.project ⟨x i,hx i hi⟩ (p.centers x)
  have h : p.avg (fun i => distSq z (p.centers x) + distSq z (x i)) ≤
      p.avg (fun i => distSq (p.centers x) (x i)) := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : p.mass j = 0
    · simp [hj]
    · exact mul_le_mul_of_nonneg_left (he _ (hx j (lt_of_le_of_ne (p.nonneg j) (Ne.symm hj))))
        (p.nonneg j)
  rw [p.add,p.const] at h
  have ez := distSq_zero (le_antisymm (by linarith [p.centers_least x z])
    (distSq_nonneg z (p.centers x)))
  exact ez ▸ hz

end Law

end Holant.Channel.Filtration
