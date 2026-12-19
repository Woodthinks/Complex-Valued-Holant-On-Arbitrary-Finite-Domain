import Holant.ChannelFlagMetric
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Monoid

/-!
# The compact space of bounded flags

Pointwise coordinates suffice for topology. The squared distance from a
fixed flag is a continuous quadratic on each of finitely many closed
apartments. This proves existence of all the minimizers used in rounding.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

theorem closed_all {X : Type} [TopologicalSpace X] {p : I → X → Prop}
    (h : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [show {x | ∀ i, p i x} = ⋂ i, {x | p i x} by ext; simp]
  exact isClosed_iInter h

instance : TopologicalSpace (Flag K V) := TopologicalSpace.induced Flag.ht inferInstance

theorem continuous_ht (v : V) : Continuous (fun x : Flag K V => x.ht v) :=
  (continuous_apply v).comp (show Continuous (Flag.ht (K := K) (V := V)) from continuous_induced_dom)

theorem closed_range : IsClosed (Set.range (Flag.ht (K := K) (V := V))) := by
  have e : Set.range (Flag.ht (K := K) (V := V)) =
      {w : V → ℝ | w 0 = -2} ∩
      {w | ∀ v, ∀ _ : v ≠ 0, -1 ≤ w v} ∩
      {w | ∀ v, w v ≤ 1} ∩
      {w | ∀ v u, w (v+u) ≤ max (w v) (w u)} ∩
      {w | ∀ (a : K) v, w (a • v) ≤ w v} := by
    ext w
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨⟨⟨x.zero,x.lower⟩,x.upper⟩,x.add⟩,x.smul⟩
    · rintro ⟨⟨⟨⟨z,l⟩,u⟩,a⟩,s⟩
      exact ⟨⟨w,z,l,u,a,s⟩,rfl⟩
  rw [e]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_eq (continuous_apply _) continuous_const
  · refine closed_all fun v => ?_
    by_cases h : v = 0
    · simp [h]
    · simpa [h] using (isClosed_le (continuous_const (y := (-1 : ℝ)))
        (continuous_apply v (A := fun _ : V => ℝ)))
  · exact closed_all fun v => isClosed_le (continuous_apply _) continuous_const
  · exact closed_all fun v => closed_all fun u =>
      isClosed_le (continuous_apply _) ((continuous_apply v).max (continuous_apply u))
  · exact closed_all fun a => closed_all fun v =>
      isClosed_le (continuous_apply _) (continuous_apply _)

instance : CompactSpace (Flag K V) := by
  constructor
  have h : Topology.IsInducing (Flag.ht (K := K) (V := V)) := ⟨rfl⟩
  rw [h.isCompact_iff,Set.image_univ]
  apply (isCompact_Icc (a := fun _ : V => (-2 : ℝ)) (b := fun _ => 1)).of_isClosed_subset
    closed_range
  rintro _ ⟨x,rfl⟩
  exact ⟨fun v => x.zero.symm.trans_le (x.zero_le v),x.upper⟩

theorem closed_adapted (b : Basis I K V) : IsClosed {x : Flag K V | Adapted x b} := by
  unfold Adapted
  refine closed_all fun v => closed_all fun i => ?_
  by_cases h : b.repr v i = 0
  · simp [h]
  · simpa [h] using isClosed_le (continuous_ht (K := K) (b i)) (continuous_ht v)

variable [Finite V] [FiniteDimensional K V]

theorem continuous_squared (z : Flag K V) : Continuous (fun x => squared x z) := by
  let B := Basis (Index K V) K V
  let _ : Finite B := Finite.of_injective (fun b : B => (⇑b))
    (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  rw [continuous_iff_isClosed]
  intro s hs
  let f := fun (b : B) (x : Flag K V) => ∑ i, (x.ht (b i) - z.ht (b i)) ^ 2
  have hf (b : B) : Continuous (f b) :=
    continuous_finsetSum _ fun i _ => ((continuous_ht _).sub continuous_const).pow _
  have eq : (fun x => squared x z) ⁻¹' s =
      ⋃ b : {b : B // Adapted z b}, {x | Adapted x b.val} ∩ (f b.val ⁻¹' s) := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro h
      refine ⟨⟨common x z,second_common _ _⟩,first_common _ _,?_⟩
      change squared x z ∈ s at h
      rw [squared_eq (first_common x z) (second_common x z)] at h
      exact h
    · rintro ⟨b,hb,h⟩
      change squared x z ∈ s
      rw [squared_eq hb b.property]
      exact h
  rw [eq]
  exact isClosed_iUnion_of_finite fun b => (closed_adapted b.val).inter (hs.preimage (hf _))

end Holant.Channel.Filtration
