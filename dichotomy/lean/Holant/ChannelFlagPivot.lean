import Holant.ChannelFlagAverage

/-!
# Ordered bases and pivot indices

For a fixed order the height of a nonzero vector is the weight at the
last nonzero coordinate. A subspace has a finite set of possible last
coordinates, independent of the weights later assigned to the basis.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

open scoped Classical

variable [Fintype I] {b : Basis I K V} {x y : Flag K V}

theorem Adapted.attains (hx : Adapted x b) {v : V} (hv : v ≠ 0) :
    ∃ i, b.repr v i ≠ 0 ∧ x.ht v = x.ht (b i) := by
  by_contra! hn
  have he : x.ht (∑ i, b.repr v i • b i) < x.ht v := by
    refine x.sum_lt _ _ (x.zero_lt hv) fun i _ => ?_
    by_cases h : b.repr v i = 0
    · simpa [h] using x.zero_lt hv
    exact (x.smul _ _).trans_lt ((hx _ _ h).lt_of_ne (Ne.symm (hn i h)))
  rw [b.sum_repr] at he
  exact he.false

theorem Adapted.relax (hx : Adapted x b) (hy : Adapted y b)
    (h : ∀ i j, x.ht (b i) ≤ x.ht (b j) → y.ht (b i) ≤ y.ht (b j))
    {u v : V} (e : x.ht u ≤ x.ht v) : y.ht u ≤ y.ht v := by
  by_cases hv : v = 0
  · have hu : u = 0 := by
      by_contra hu
      exact (x.zero_lt hu).not_ge (hv ▸ e)
    rw [hu,hv]
  obtain ⟨j,hj,he⟩ := hx.attains hv
  refine by_coordinates y b _ (y.zero.symm.trans_le (y.zero_le v)) fun i hi => ?_
  exact (h i j ((hx _ _ hi).trans (e.trans_eq he))).trans (hy _ _ hj)

variable [LinearOrder I]

def Leads (b : Basis I K V) (v : V) (i : I) : Prop :=
  b.repr v i ≠ 0 ∧ ∀ j, b.repr v j ≠ 0 → j ≤ i

def pivotsOf (b : Basis I K V) (U : Submodule K V) :=
  univ.filter fun i => ∃ v ∈ U, Leads b v i

theorem Leads.attains {v : V} {i : I} (h : Leads b v i) (hx : Adapted x b)
    (hw : Monotone (fun i => x.ht (b i))) : x.ht v = x.ht (b i) :=
  le_antisymm (by_coordinates x b _ (x.zero.symm.trans_le (x.zero_le _))
    (fun j hj => hw (h.2 j hj))) (hx _ _ h.1)

theorem pivot_iff (hx : Adapted x b) (hs : StrictMono (fun i => x.ht (b i))) (U : Submodule K V)
    (i : I) : i ∈ pivotsOf b U ↔ ∃ v ∈ U, v ≠ 0 ∧ x.ht v = x.ht (b i) := by
  simp only [pivotsOf,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨v,hv,h⟩
    exact ⟨v,hv,fun e => h.1 (by simp [e]),h.attains hx hs.monotone⟩
  · rintro ⟨v,hv,hn,e⟩
    obtain ⟨j,hj,he⟩ := hx.attains hn
    have ij : j = i := hs.injective (he.symm.trans e)
    subst j
    exact ⟨v,hv,hj,fun k hk => hs.le_iff_le.mp ((hx _ _ hk).trans_eq e)⟩

def marker (U : Submodule K V) : Flag K V where
  ht v := if v = 0 then -2 else if v ∈ U then -1 else 1
  zero := by simp
  lower v h := by simp only [ite_eq_right h]; split <;> norm_num
  upper v := by split_ifs <;> norm_num
  add v w := by
    by_cases hv : v = 0
    · subst v
      rw [zero_add]
      exact le_max_right _ _
    by_cases hw : w = 0
    · subst w
      rw [add_zero]
      exact le_max_left _ _
    rw [ite_eq_right hv,ite_eq_right hw]
    by_cases h : v ∈ U ∧ w ∈ U
    · rw [ite_eq_left h.1,ite_eq_left h.2,ite_eq_left (U.add_mem h.1 h.2)]
      split <;> norm_num
    · split_ifs <;> norm_num
      all_goals tauto
  smul a v := by
    by_cases hv : v = 0
    · simp [hv]
    rw [ite_eq_right hv]
    by_cases h : v ∈ U
    · rw [ite_eq_left h,ite_eq_left (U.smul_mem a h)]
      split <;> norm_num
    · rw [ite_eq_right h]
      split_ifs <;> norm_num

theorem marker_zero (U : Submodule K V) : level (marker U) 0 (by norm_num) = U := by
  ext v
  change (marker U).ht v ≤ 0 ↔ _
  by_cases hv : v = 0
  · simp [hv,Flag.zero]
  simp only [marker,ite_eq_right hv]
  split <;> simp_all

end Holant.Channel.Filtration
