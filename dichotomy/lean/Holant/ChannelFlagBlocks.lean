import Holant.ChannelFlagAlignment

/-!
# Rational candidates for the flag barycenter

In an ordered chamber the objective is a positive definite quadratic
with a known linear term. Each block of equal minimizing weights has the
mean of the corresponding linear coordinates. Thus only a finite list of
partitions is needed, even when the inputs have arbitrarily large height.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

open Filter Topology
open scoped Classical
variable {n : ℕ} {w u g : Fin n → ℝ}

def mix (w u : Fin n → ℝ) (t : ℝ) (i : Fin n) := (1-t)*w i + t*u i

theorem mix_in_box (hw : Box w) (hu : Box u) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    Box (mix w u t) := by
  intro i
  unfold mix
  constructor
  · linarith [mul_le_mul_of_nonneg_left (hw i).1 (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left (hu i).1 h₀]
  · linarith [mul_le_mul_of_nonneg_left (hw i).2 (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left (hu i).2 h₀]

theorem mix_sorted (hm : Monotone w) (hu : ∀ i j, w i = w j → u i = u j) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ Monotone (mix w u t) := by
  have hc (i : Fin n) : Continuous (fun t => mix w u t i) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j, i ≤ j → mix w u t i ≤ mix w u t j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i ≤ j
    · rcases (hm h).eq_or_lt with e|e
      · exact Eventually.of_forall fun t _ => by rw [mix,mix,e,hu i j e]
      · have e₀ : mix w u 0 i < mix w u 0 j := by simpa [mix] using e
        exact ((hc i).continuousAt.eventually_lt (hc j).continuousAt e₀).filter_mono
          nhdsWithin_le_nhds |>.mono (fun _ he _ => he.le)
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t,⟨ht,hu⟩,h⟩ := (ht.and h).exists
  exact ⟨t,ht,hu,fun i j => h i j⟩

def loss (g w : Fin n → ℝ) := ∑ i, (w i*w i - 2*(w i*g i))

def mean (g : Fin n → ℝ) (s : Finset (Fin n)) : ℝ := (∑ j ∈ s, g j) / s.card

theorem mean_box (hg : Box g) {s : Finset (Fin n)} (hs : s.Nonempty) :
    -1 ≤ mean g s ∧ mean g s ≤ 1 := by
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  rw [mean,le_div_iff₀ hn,div_le_iff₀ hn]
  constructor
  · simpa [mul_comm] using
      (sum_le_sum (s := s) (f := fun _ => (-1 : ℝ)) (g := g) (fun i _ => (hg i).1))
  · simpa using
      (sum_le_sum (s := s) (f := g) (g := fun _ => (1 : ℝ)) (fun i _ => (hg i).2))

def groupAt (w : Fin n → ℝ) (i : Fin n) := univ.filter (fun j => w j = w i)

theorem fit_block (hw : Box w) (hg : Box g) (hm : Monotone w)
    (hl : ∀ v : Fin n → ℝ, Box v → Monotone v → loss g w ≤ loss g v) (i : Fin n) :
    w i = mean g (groupAt w i) := by
  let s := groupAt w i
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  let m := mean g s
  let u := fun j => if w j = w i then m else w j
  have hu : Box u := by
    intro j
    unfold u
    split
    · exact mean_box hg hs
    · exact hw j
  obtain ⟨t,ht,h₁,hv⟩ := mix_sorted (u := u) hm (fun j k e => by simp only [u,e])
  have hv₀ := hl _ (mix_in_box hw hu ht.le h₁) hv
  let a := (t*t-2*t)*(w i - m)^2
  let b := 2*t*(w i-m)
  have eq : loss g (mix w u t) - loss g w = (s.card : ℝ)*a := by
    rw [loss,loss,← sum_sub_distrib]
    have em : (∑ j ∈ s, (g j-m)) = 0 := by
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul,show m = mean g s from rfl,mean,
        mul_div_cancel₀ _ hn.ne',sub_self]
    have ea : (∑ j ∈ s, (a + b*(g j-m))) = (s.card : ℝ)*a := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,em,mul_zero,add_zero]
    rw [← ea]
    refine (sum_subset (subset_univ s) ?_).symm.trans (sum_congr rfl ?_)
    · intro j _ h
      have ne : w j ≠ w i := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      simp only [mix,u,ite_eq_right ne]
      ring
    · intro j hj
      have e : w j = w i := (mem_filter.mp hj).2
      simp only [mix,u,e,ite_true,a,b]
      ring
  by_contra h
  have he : t*t-2*t < 0 := by nlinarith
  have ha : a < 0 := mul_neg_of_neg_of_pos he (sq_pos_of_ne_zero (sub_ne_zero.mpr h))
  exact (sub_nonneg.mpr hv₀).not_gt (eq.trans_lt (mul_neg_of_pos_of_neg hn ha))

end Holant.Channel.Filtration
