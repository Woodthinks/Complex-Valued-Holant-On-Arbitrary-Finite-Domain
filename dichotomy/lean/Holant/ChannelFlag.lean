import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Weighted flags over finite fields

A height is constant on each layer of the filtration. The value at zero
lies strictly below every allowed weight. Minimizing twice over bases
gives the pivot rule for constructing a common adapted basis.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration

open Module Finset

variable {K V I J : Type} [Field K] [AddCommGroup V] [Module K V]

@[ext] structure Flag (K V : Type) [Field K] [AddCommGroup V] [Module K V] where
  ht : V → ℝ
  zero : ht 0 = -2
  lower : ∀ v, v ≠ 0 → -1 ≤ ht v
  upper : ∀ v, ht v ≤ 1
  add : ∀ v w, ht (v+w) ≤ max (ht v) (ht w)
  smul : ∀ (a : K) v, ht (a • v) ≤ ht v

variable (x y : Flag K V)

theorem Flag.zero_lt {v : V} (hv : v ≠ 0) : x.ht 0 < x.ht v :=
  (show x.ht 0 < -1 from x.zero.trans_lt (by norm_num)).trans_le (x.lower v hv)

theorem Flag.zero_le (v : V) : x.ht 0 ≤ x.ht v := by
  by_cases h : v = 0
  · exact h ▸ le_rfl
  · exact (x.zero_lt h).le

theorem Flag.sum_le (s : Finset I) (f : I → V) {a : ℝ} (ha : x.ht 0 ≤ a)
    (hf : ∀ i ∈ s, x.ht (f i) ≤ a) : x.ht (∑ i ∈ s, f i) ≤ a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (x.add _ _).trans (max_le (hf i (by simp))
      (ih (fun j hj => hf j (by simp [hj]))))

theorem Flag.sum_lt (s : Finset I) (f : I → V) {a : ℝ} (ha : x.ht 0 < a)
    (hf : ∀ i ∈ s, x.ht (f i) < a) : x.ht (∑ i ∈ s, f i) < a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (x.add _ _).trans_lt (max_lt (hf i (by simp))
      (ih (fun j hj => hf j (by simp [hj]))))

def Adapted (x : Flag K V) (b : Basis I K V) : Prop :=
  ∀ v i, b.repr v i ≠ 0 → x.ht (b i) ≤ x.ht v

variable [Fintype I]

def cost (x : Flag K V) (b : Basis I K V) := ∑ i, x.ht (b i)

theorem replace [DecidableEq I] (b : Basis I K V) (i : I) (v : V)
    (h : b.repr v i ≠ 0) : ∃ c : Basis I K V, (⇑c) = Function.update (⇑b) i v := by
  let u := Function.update (⇑b) i v
  let W := Submodule.span K (Set.range u)
  have hv : v ∈ W := Submodule.subset_span ⟨i,Function.update_self _ _ _⟩
  have hu (j : I) (hj : j ≠ i) : b j ∈ W :=
    Submodule.subset_span ⟨j,Function.update_of_ne hj _ _⟩
  have hm : (∑ j ∈ univ.erase i, b.repr v j • b j) ∈ W :=
    W.sum_mem (fun j hj => W.smul_mem _ (hu j (mem_erase.mp hj).1))
  have hi : b i ∈ W := by
    have he := b.sum_repr v
    rw [← add_sum_erase _ _ (mem_univ i)] at he
    rw [← W.smul_mem_iff h,eq_sub_of_add_eq he]
    exact W.sub_mem hv hm
  have hs : ⊤ ≤ W := by
    rw [← b.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    by_cases hj : j = i
    · exact hj.symm ▸ hi
    · exact hu j hj
  exact ⟨basisOfTopLeSpanOfCardEqFinrank u hs (finrank_eq_card_basis b).symm,
    coe_basisOfTopLeSpanOfCardEqFinrank _ _ _⟩

theorem cost_replace [DecidableEq I] {b c : Basis I K V} {i : I} {v : V}
    (h : (⇑c) = Function.update (⇑b) i v) :
    cost x c = x.ht v + ∑ j ∈ univ.erase i, x.ht (b j) := by
  unfold cost
  rw [← add_sum_erase _ _ (mem_univ i),h,Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]

theorem pivots [Finite V] (b₀ : Basis I K V) :
    ∃ b : Basis I K V, Adapted x b ∧
      ∀ v i, b.repr v i ≠ 0 → x.ht v = x.ht (b i) → y.ht (b i) ≤ y.ht v := by
  classical
  let _ : Finite (Basis I K V) := Finite.of_injective (fun b : Basis I K V => (⇑b))
    (fun _ _ h => DFunLike.ext _ _ (congrFun h))
  obtain ⟨m,_,hm⟩ := Set.exists_min_image Set.univ (cost x) (Set.toFinite _) ⟨b₀,Set.mem_univ _⟩
  obtain ⟨b,hb,hb'⟩ := Set.exists_min_image {b | cost x b = cost x m} (cost y) (Set.toFinite _)
    ⟨m,rfl⟩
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

/-- Greedy elimination within one height at a time. Any terms incompatible
with the second flag have strictly smaller first height. Their sum is a
smaller counterexample. -/
theorem simultaneous [Finite V] (b₀ : Basis I K V) :
    ∃ b : Basis I K V, Adapted x b ∧ Adapted y b := by
  classical
  obtain ⟨b,hx,hy⟩ := pivots x y b₀
  refine ⟨b,hx,?_⟩
  let bad := {v : V | ∃ i, b.repr v i ≠ 0 ∧ y.ht v < y.ht (b i)}
  intro z j hz
  by_contra! lt
  obtain ⟨v,hv,m⟩ := Set.exists_min_image bad x.ht (Set.toFinite _) ⟨z,j,hz,lt⟩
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

end Holant.Channel.Filtration
