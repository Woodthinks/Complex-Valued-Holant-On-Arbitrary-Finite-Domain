import Holant.ChannelFlagTriangular

/-!
# Simultaneous frames over arbitrary coefficient fields

Even over an infinite field two split filtrations have a common
adapted basis. For the elimination argument only the sets of possible
heights and costs have to be finite.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Triangular

open Module Finset Matrix
open scoped Classical

variable {K D : Type} [Field K] [Fintype D] [DecidableEq D]


section Split

variable {V : Type} [AddCommGroup V] [Module K V]
  {x y : Flag K V} {a c : Basis D K V}

omit [DecidableEq D] in
theorem finite_range (h : Adapted x a) : Set.Finite (Set.range x.ht) := by
  refine ((Set.finite_range fun i => x.ht (a i)).insert (x.ht 0)).subset ?_
  rintro _ ⟨v,rfl⟩
  by_cases hv : v = 0
  · exact Or.inl (by rw [hv])
  · obtain ⟨i,_,e⟩ := h.attains hv
    exact Or.inr ⟨i,e.symm⟩

omit [DecidableEq D] in
theorem finite_cost (h : Adapted x a) : Set.Finite (Set.range (cost (I := D) x)) := by
  let _ := (finite_range h).fintype
  let t := fun w : D → Set.range x.ht => ∑ i, (w i).val
  refine (Set.finite_range t).subset ?_
  rintro _ ⟨b,rfl⟩
  exact ⟨fun i => ⟨x.ht (b i),b i,rfl⟩,rfl⟩

theorem least {B : Type} (f : B → ℝ) (hf : Set.Finite (Set.range f))
    (s : Set B) (hs : s.Nonempty) :
    ∃ b ∈ s, ∀ c ∈ s, f b ≤ f c := by
  obtain ⟨_,⟨b,hb,rfl⟩,m⟩ := Set.exists_min_image (f '' s) _root_.id
    (hf.subset (Set.image_subset_range _ _)) (hs.image _)
  exact ⟨b,hb,fun c hc => m _ ⟨c,hc,rfl⟩⟩

omit [DecidableEq D] in
theorem greedy (ha : Adapted x a) (hc : Adapted y c) :
    ∃ b : Basis D K V, Adapted x b ∧
      ∀ v i, b.repr v i ≠ 0 → x.ht v = x.ht (b i) → y.ht (b i) ≤ y.ht v := by
  obtain ⟨m,_,hm⟩ := least _ (finite_cost ha) Set.univ ⟨a,Set.mem_univ _⟩
  obtain ⟨b,hb,hb'⟩ := least _ (finite_cost hc) {b | cost x b = cost x m} ⟨m,rfl⟩
  change cost x b = cost x m at hb
  refine ⟨b,?_,?_⟩
  · intro v i h
    obtain ⟨c,hc⟩ := replace b i v h
    have he := hm c (Set.mem_univ _)
    rw [← hb,cost_replace x hc,cost,← add_sum_erase _ _ (mem_univ i)] at he
    exact le_of_add_le_add_right he
  · intro v i h eq
    obtain ⟨c,hc⟩ := replace b i v h
    have hg : cost x c = cost x m := by
      rw [← hb,cost_replace x hc,eq,cost,← add_sum_erase _ _ (mem_univ i)]
    have he := hb' c hg
    rw [cost_replace y hc,cost,← add_sum_erase _ _ (mem_univ i)] at he
    exact le_of_add_le_add_right he


omit [DecidableEq D] in
theorem common_split (ha : Adapted x a) (hc : Adapted y c) :
    ∃ b : Basis D K V, Adapted x b ∧ Adapted y b := by
  obtain ⟨b,hx,hy⟩ := greedy ha hc
  refine ⟨b,hx,?_⟩
  let bad := {v : V | ∃ i, b.repr v i ≠ 0 ∧ y.ht v < y.ht (b i)}
  intro z j hz
  by_contra! lt
  obtain ⟨v,hv,m⟩ := least x.ht (finite_range ha) bad ⟨z,j,hz,lt⟩
  obtain ⟨i,hi,yi⟩ := hv
  have vn : v ≠ 0 := by rintro rfl; simp at hi
  let f := fun l => b.repr v l • b l
  let s := univ.filter fun l => y.ht v < y.ht (b l)
  let w := ∑ l ∈ s, f l
  have hw : x.ht w < x.ht v := by
    apply x.sum_lt _ _ (x.zero_lt vn)
    intro l hl
    by_cases h : b.repr v l = 0
    · simpa [f,h] using x.zero_lt vn
    · refine (x.smul _ _).trans_lt ((hx v l h).lt_of_ne ?_)
      exact fun e => (mem_filter.mp hl).2.not_ge (hy v l h e.symm)
  have hyw : y.ht w ≤ y.ht v := by
    have e : w + (∑ l ∈ univ.filter (fun l => ¬ y.ht v < y.ht (b l)), f l) = v :=
      (sum_filter_add_sum_filter_not _ _ _).trans (b.sum_repr v)
    rw [eq_sub_of_add_eq e,sub_eq_add_neg,← neg_one_smul K]
    refine (y.add _ _).trans (max_le le_rfl ((y.smul _ _).trans ?_))
    apply y.sum_le _ _ (y.zero_le v)
    exact fun l hl => (y.smul _ _).trans (not_lt.mp (mem_filter.mp hl).2)
  have he : b.repr w i = b.repr v i := by
    simp [w,s,f,map_sum,Finsupp.finsetSum_apply,Basis.repr_self,
      Finsupp.single_apply,yi]
  exact hw.not_ge (m w ⟨i,he.symm ▸ hi,hyw.trans_lt yi⟩)



theorem iso_transition {u v : D → ℝ} (ha : Adapted x a) (hc : Adapted x c)
    {r : ℝ} (hr : 0 < r) (hu : ∀ i, x.ht (a i) = r * u i)
    (hv : ∀ i, x.ht (c i) = r * v i) : Iso u v (Fiber.transition a c) := by
  constructor
  · intro i j h
    exact le_of_mul_le_mul_left ((hv i).symm.trans_le ((hc _ _ h).trans_eq (hu j))) hr
  · intro i j h
    exact le_of_mul_le_mul_left ((hu i).symm.trans_le ((ha _ _ h).trans_eq (hv j))) hr

end Split

end Triangular

end Holant.Channel.Filtration