import Holant.ChannelFlagGap

/-!
# Flags specified in one basis

A height is the maximum coordinate weight in the support. Consequently
the segment in any common basis is bounded above, at every vector, by
the pointwise average of the endpoint heights.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

open scoped Classical
variable [Fintype I]

def height (b : Basis I K V) (w : I → ℝ) (v : V) :=
  (insert (-2) ((univ.filter (fun i => b.repr v i ≠ 0)).image w)).max'
    (Finset.insert_nonempty _ _)

theorem height_le {b : Basis I K V} {w : I → ℝ} {v : V} {u : ℝ} :
    height b w v ≤ u ↔ -2 ≤ u ∧ ∀ i, b.repr v i ≠ 0 → w i ≤ u := by
  simp [height,Finset.max'_le_iff]

theorem height_zero (b : Basis I K V) (w : I → ℝ) (v : V) : -2 ≤ height b w v :=
  (height_le.mp le_rfl).1

theorem height_coordinate {b : Basis I K V} {v : V} (w : I → ℝ) {i : I}
    (h : b.repr v i ≠ 0) : w i ≤ height b w v := (height_le.mp le_rfl).2 _ h

def Box (w : I → ℝ) := ∀ i, -1 ≤ w i ∧ w i ≤ 1

def frame (b : Basis I K V) (w : I → ℝ) (hw : Box w) : Flag K V where
  ht := height b w
  zero := (height_le.mpr ⟨le_rfl,by simp⟩).antisymm (height_zero ..)
  lower v hv := by
    obtain ⟨i,hi⟩ : ∃ i, b.repr v i ≠ 0 := by
      by_contra! h
      exact hv (b.repr.injective (by rw [map_zero]; ext i; exact h i))
    exact (hw i).1.trans (height_coordinate w hi)
  upper v := height_le.mpr ⟨by norm_num,fun i _ => (hw i).2⟩
  add v u := by
    refine height_le.mpr ⟨(height_zero b w v).trans (le_max_left _ _),fun i hi => ?_⟩
    by_cases h : b.repr v i = 0
    · rw [map_add,Finsupp.add_apply,h,zero_add] at hi
      exact (height_coordinate w hi).trans (le_max_right _ _)
    · exact (height_coordinate w h).trans (le_max_left _ _)
  smul a v := by
    refine height_le.mpr ⟨height_zero b w v,fun i hi => height_coordinate w ?_⟩
    intro h
    exact hi (by simp [h])

theorem frame_at (b : Basis I K V) (w : I → ℝ) (hw : Box w) (i : I) :
    (frame b w hw).ht (b i) = w i := by
  refine (height_le.mpr ⟨(by norm_num : (-2 : ℝ) ≤ -1).trans (hw i).1,?_⟩).antisymm
    (height_coordinate w (i := i) (by simp))
  intro j hj
  by_cases h : j = i
  · exact h ▸ le_rfl
  · exact False.elim (hj (by rw [Basis.repr_self,Finsupp.single_eq_of_ne h]))

theorem frame_adapted (b : Basis I K V) (w : I → ℝ) (hw : Box w) :
    Adapted (frame b w hw) b := by
  intro v i h
  rw [frame_at]
  exact height_coordinate w h

variable {x y z : Flag K V} {b : Basis I K V}

theorem by_coordinates (x : Flag K V) (b : Basis I K V) (v : V) {t : ℝ} (ht : -2 ≤ t)
    (hi : ∀ i, b.repr v i ≠ 0 → x.ht (b i) ≤ t) : x.ht v ≤ t := by
  have e := x.zero.trans_le ht
  rw [← b.sum_repr v]
  apply x.sum_le _ _ e
  intro i _
  by_cases hv : b.repr v i = 0
  · simpa [hv] using e
  · exact (x.smul _ _).trans (hi i hv)

theorem Adapted.unique (hx : Adapted x b) (hy : Adapted y b)
    (e : ∀ i, x.ht (b i) = y.ht (b i)) : x = y := by
  apply Flag.ext
  funext v
  exact (by_coordinates x b v (y.zero.symm.trans_le (y.zero_le v))
    (fun i h => (e i).trans_le (hy v i h))).antisymm
    (by_coordinates y b v (x.zero.symm.trans_le (x.zero_le v))
      (fun i h => (e i).symm.trans_le (hx v i h)))

omit [Fintype I] in
theorem coordinate_box (x : Flag K V) (b : Basis I K V) : Box (fun i => x.ht (b i)) :=
  fun i => ⟨x.lower _ (b.ne_zero i),x.upper _⟩

omit [Fintype I] in
theorem blend_box (x y : Flag K V) (b : Basis I K V) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Box (fun i => (1-t)*x.ht (b i) + t*y.ht (b i)) := by
  intro i
  obtain ⟨a,c⟩ := coordinate_box x b i
  obtain ⟨d,e⟩ := coordinate_box y b i
  dsimp at *
  constructor
  · linarith [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left d ht]
  · linarith [mul_le_mul_of_nonneg_left c (sub_nonneg.mpr hu),mul_le_mul_of_nonneg_left e ht]

def Between (x y z : Flag K V) (t : ℝ) : Prop :=
  ∃ b : Basis (Index K V) K V, Adapted x b ∧ Adapted y b ∧ Adapted z b ∧
    ∀ i, z.ht (b i) = (1-t)*x.ht (b i) + t*y.ht (b i)

variable [Finite V] [FiniteDimensional K V]

def segment (x y : Flag K V) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :=
  frame (common x y) _ (blend_box x y (common x y) ht hu)

theorem segment_between (x y : Flag K V) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    Between x y (segment x y ht hu) t :=
  ⟨common x y,first_common x y,second_common x y,frame_adapted _ _ _,frame_at _ _ _⟩

end Holant.Channel.Filtration
