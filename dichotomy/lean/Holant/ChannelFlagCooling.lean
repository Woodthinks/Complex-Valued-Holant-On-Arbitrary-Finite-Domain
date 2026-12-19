import Holant.TorusDiagonal
import Holant.WeightDeletion

/-!
# A surviving set of labels is a physical projector

For each inverse temperature, the logarithmic marginal response gives
a diagonal tangent. Its exponential is the ratio of the tilted and
original marginals. Passing to the limit and taking the support of
this diagonal gives just the labels attained on the zero face.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Channel.Filtration

open Matrix Gauge Corners Mixing Interpolation Finset Weight Filter Topology
open scoped Classical

variable {X Y D : Type} [Fintype X] [DecidableEq X] [Fintype Y] {S : Set (Op X)}

theorem diagonal_support (h1 : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (U : Rot X) (p : X → ℂ) (hp : tab (rotateDiagonal U p) ∈ cone (tab '' S)) :
    tab (rotateDiagonal U (fun i => if p i ≠ 0 then 1 else 0)) ∈ cone (tab '' S) := by
  apply cone_iff_copies.mpr
  intro n
  have hv := cone_iff_copies.mp hp n
  rw [rotate_tensor] at hv ⊢
  refine spectral_substitution (copies_multiplicative hm n) hv ?_ (.inr (copies_one h1 n))
  have h (x : Fin n → X) : (∏ i, if p (x i) ≠ 0 then (1:ℂ) else 0) =
      if (∏ i,p (x i)) ≠ 0 then 1 else 0 := by
    simp only [Finset.prod_ne_zero_iff]
    split_ifs with he
    · exact prod_eq_one fun i hi => ite_eq_left (he i hi)
    push Not at he
    obtain ⟨i,hi,hz⟩ := he
    exact prod_eq_zero hi (ite_eq_right (not_not.mpr hz))
  intro x y he
  rw [h,h,he]

theorem diagonal_limit (h1 : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (U : Rot X) (q : ℕ → X → ℝ) (p : X → ℝ)
    (h : ∀ n, realRotate U (q n) ∈ tangent S)
    (ht : ∀ i,Tendsto (fun n => Real.exp (q n i)) atTop (𝓝 (p i))) :
    tab (realRotate U p) ∈ cone (tab '' S) := by
  have hc : Continuous (fun x => tab (realRotate U x)) := by
    apply continuous_pi
    intro z
    exact (readDiagonal U).continuous_of_finiteDimensional.matrix_elem _ _
  have hw : Tendsto (fun n i => Real.exp (q n i)) atTop (𝓝 p) := tendsto_pi_nhds.mpr ht
  have he := (hc.tendsto p).comp hw
  apply (hull_closed _).mem_of_tendsto he
  refine Filter.Eventually.of_forall fun n => ?_
  simpa only [Function.comp_apply,one_mul,cone] using tilt_mem h1 hm (h n) 1

theorem cool_support (h1 : 1 ∈ S) (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (U : Rot X) (a : X → D) (l : Y → D) (f s : Y → ℝ)
    (hf : ∀ y,0 < f y) (hs : ∀ y,0 ≤ s y) (ha : ∀ i,∃ y,l y = a i)
    (h : ∀ n : ℕ,
      realRotate U (Pattern.response l f (-(n:ℝ) • s) ∘ a) ∈ tangent S) :
    tab (rotateDiagonal U (fun i => if ∃ y,l y = a i ∧ s y = 0 then 1 else 0)) ∈
      cone (tab '' S) := by
  let p (i : X) := marginal l (Weight.keep f s) (a i) / marginal l f (a i)
  have pos (g : Y → ℝ) (hg : ∀ y,0 < g y) (i : X) : 0 < marginal l g (a i) := by
    obtain ⟨y,hy⟩ := ha i
    exact (marginal_positive l (fun y => (hg y).le) _).mpr ⟨y,hy,hg y⟩
  have ht : tab (realRotate U p) ∈ cone (tab '' S) := by
    refine diagonal_limit h1 hm U _ p h ?_
    intro i
    have he (n : ℕ) : Real.exp ((Pattern.response l f (-(n:ℝ) • s) ∘ a) i) =
        marginal l (cool f s n) (a i) / marginal l f (a i) := by
      rw [Function.comp_apply,Pattern.response,Real.exp_sub,Real.exp_log
        (pos _ (tilt_pos hf _) i),Real.exp_log (pos _ hf i)]
      rfl
    simp only [he]
    exact (cool_marginal f hs l (a i)).div_const _
  have hk (y : Y) : 0 ≤ Weight.keep f s y := by
    unfold Weight.keep
    split
    · exact (hf y).le
    exact le_rfl
  have hp (i : X) : (p i : ℂ) ≠ 0 ↔ ∃ y,l y = a i ∧ s y = 0 := by
    have h₀ := marginal_nonneg l (Weight.keep f s) hk (a i)
    rw [Ne,Complex.ofReal_eq_zero,show p i = marginal l (Weight.keep f s) (a i) / marginal l f (a i) from rfl,
      div_eq_zero_iff,or_iff_left (pos f hf i).ne',← Ne,
      ← h₀.lt_iff_ne',marginal_positive l hk]
    exact exists_congr fun y => and_congr_right fun _ => by
      by_cases e : s y = 0 <;> simp [Weight.keep,e,hf]
  have he := diagonal_support h1 hm U (fun i => (p i:ℂ)) ht
  simp only [hp] at he
  exact he

end Holant.Channel.Filtration