import Holant.WeightTilt

/-!
# Equality of marginals from logarithmic moment tests

The test uses strictly positive distributions before the limit. The
limit itself may have zeros. Eventual strict order suffices for every
coordinate where the two limits differ.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

open Filter Topology

omit [Fintype X] in
theorem log_compare [Fintype J] {a b : J → ℝ} {u v : ℕ → J → ℝ}
    (ha : ∀ i, Tendsto (fun n => u n i) atTop (𝓝 (a i)))
    (hb : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (b i)))
    (hp : ∀ n i, a i ≠ b i → 0 < u n i ∧ 0 < v n i)
    (ht : ∀ n, ∑ i, (a i - b i) * (Real.log (u n i) - Real.log (v n i)) = 0) :
    a = b := by
  let f := fun n i => (a i - b i) * (Real.log (u n i) - Real.log (v n i))
  have step (i : J) : ∀ᶠ n in atTop, 0 ≤ f n i ∧ (a i ≠ b i → 0 < f n i) := by
    rcases lt_trichotomy (a i) (b i) with e|e|e
    · filter_upwards [(ha i).eventually_lt (hb i) e] with n h
      have he : 0 < f n i :=
        mul_pos_of_neg_of_neg (sub_neg.mpr e) (sub_neg.mpr (Real.log_lt_log (hp n i e.ne).1 h))
      exact ⟨he.le,fun _ => he⟩
    · exact Eventually.of_forall (fun _ => by simp [f,e])
    filter_upwards [(hb i).eventually_lt (ha i) e] with n h
    have he : 0 < f n i :=
      mul_pos (sub_pos.mpr e) (sub_pos.mpr (Real.log_lt_log (hp n i e.ne').2 h))
    exact ⟨he.le,fun _ => he⟩
  obtain ⟨n,hn⟩ := (eventually_all.mpr step).exists
  ext i
  by_contra h
  exact (sum_pos' (s := univ) (f := f n) (fun j _ => (hn j).1)
    ⟨i,mem_univ _,(hn i).2 h⟩).ne' (ht n)

def mass (l : X → Prop) (p : X → ℝ) := ∑ x, if l x then p x else 0

theorem mass_pos {p : X → ℝ} (hp : ∀ x, 0 < p x) {l : X → Prop} (hl : ∃ x, l x) :
    0 < mass l p := by
  obtain ⟨x,hx⟩ := hl
  exact sum_pos' (fun i _ => by split; exact (hp i).le; exact le_rfl)
    ⟨x,mem_univ x,by simp [hx,hp x]⟩

theorem mass_some {p : X → ℝ} {l : X → Prop} (h : mass l p ≠ 0) : ∃ x, l x := by
  by_contra! e
  exact h (by simp [mass,e])

theorem mass_limit {s : X → ℝ} (p : X → ℝ) (hs : ∀ x, 0 ≤ s x) (l : X → Prop) :
    Tendsto (fun n => mass l (cool p s n)) atTop (𝓝 (mass l (keep p s))) := by
  apply tendsto_finsetSum
  intro i _
  by_cases h : l i
  · simpa only [h,ite_true] using cool_limit p hs i
  simp only [h,ite_false]
  exact tendsto_const_nhds

end Holant.Weight
