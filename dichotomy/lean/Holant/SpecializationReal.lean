import Holant.SpecializationTower
import Mathlib.Order.Filter.Curry

/-! A common directed set of specializations. Each fixed finite collection
of real equations is respected eventually. Every approximation is algebraic
and strict comparisons survive by convergence. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Specialization
open Filter IntermediateField
open scoped Topology

abbrev Index := Finset ℝ × ℕ
def along : Filter Index := atTop.curry atTop

instance : NeBot along := by
  apply Filter.neBot_iff.mpr
  intro h
  have e : ∀ᶠ _ in along, False := by rw [h]; simp
  obtain ⟨_,he⟩ := (eventually_curry_iff.mp e).exists
  exact he.exists.choose_spec

abbrev fieldAt (s : Finset ℝ) := adjoin ℚ (s : Set ℝ)
def trial (s : Finset ℝ) : fieldAt s →+* Seq := Classical.choose (model s)

theorem approximates (s : Finset ℝ) (x : fieldAt s) : Approx x (trial s x) :=
  Classical.choose_spec (model s) x

open Classical in
def real (k : Index) (x : ℝ) : ℝ :=
  if h : x ∈ fieldAt k.1 then Classical.choose (approximates k.1 ⟨x,h⟩) k.2 else 0

theorem generated (x : ℝ) : ∀ᶠ s in atTop, x ∈ fieldAt s :=
  (eventually_ge_atTop ({x} : Finset ℝ)).mono fun _ h =>
    subset_adjoin ℚ _ (Finset.singleton_subset_iff.mp h)

theorem real_spec {s : Finset ℝ} (x : fieldAt s) :
    seq (fun n => real (s,n) x) = trial s x ∧
    Tendsto (fun n => real (s,n) x) atTop (𝓝 (x : ℝ)) := by
  simp only [real,dite_eq_left x.property]
  exact ⟨(Classical.choose_spec (approximates s x)).1,
    (Classical.choose_spec (approximates s x)).2.1⟩

theorem algebraic_real (k : Index) (x : ℝ) : IsAlgebraic ℚ (real k x) := by
  unfold real
  split
  · exact (Classical.choose_spec (approximates _ _)).2.2 _
  · exact isAlgebraic_zero

theorem tends_real (x : ℝ) : Tendsto (fun k => real k x) along (𝓝 x) := by
  apply tendsto_def.mpr
  intro t ht
  apply eventually_curry_iff.mpr
  filter_upwards [generated x] with s hs
  exact (real_spec (s := s) ⟨x,hs⟩).2 ht

theorem real_zero : ∀ᶠ k in along, real k 0 = 0 := by
  apply eventually_curry_iff.mpr
  filter_upwards with s
  have h := (real_spec (s := s) 0).1.trans (map_zero _)
  exact Germ.coe_eq.mp h

theorem real_one : ∀ᶠ k in along, real k 1 = 1 := by
  apply eventually_curry_iff.mpr
  filter_upwards with s
  have h := (real_spec (s := s) 1).1.trans (map_one _)
  exact Germ.coe_eq.mp h

theorem real_add (a b : ℝ) : ∀ᶠ k in along, real k (a + b) = real k a + real k b := by
  apply eventually_curry_iff.mpr
  filter_upwards [generated a,generated b] with s ha hb
  let x : fieldAt s := ⟨a,ha⟩
  let y : fieldAt s := ⟨b,hb⟩
  have h := (real_spec (s := s) (x+y)).1
  rw [map_add,← (real_spec x).1,← (real_spec y).1] at h
  exact Germ.coe_eq.mp h

theorem real_mul (a b : ℝ) : ∀ᶠ k in along, real k (a * b) = real k a * real k b := by
  apply eventually_curry_iff.mpr
  filter_upwards [generated a,generated b] with s ha hb
  let x : fieldAt s := ⟨a,ha⟩
  let y : fieldAt s := ⟨b,hb⟩
  have h := (real_spec (s := s) (x*y)).1
  rw [map_mul,← (real_spec x).1,← (real_spec y).1] at h
  exact Germ.coe_eq.mp h

theorem real_neg (a : ℝ) : ∀ᶠ k in along, real k (-a) = -real k a := by
  filter_upwards [real_zero,real_add (-a) a] with k h he
  rw [neg_add_cancel,h] at he
  exact eq_neg_of_add_eq_zero_left he.symm

theorem real_sub (a b : ℝ) : ∀ᶠ k in along, real k (a-b) = real k a - real k b := by
  filter_upwards [real_neg b,real_add a (-b)] with k h he
  simp only [sub_eq_add_neg,he,h]

end Holant.Specialization
