import Holant.TorusDiagonal

/-!
# A single separating diagonal

One direction of a real space of diagonal operators distinguishes every
pair distinguished by the space. Diagonalizing this one direction will
therefore suffice simultaneously at every position of every block.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel Gauge
open scoped Classical

variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem perturb (p q : X → ℝ) (s : Finset (X × X)) :
    ∃ t : ℝ, ∀ z ∈ s, (p + t • q) z.1 = (p + t • q) z.2 →
      p z.1 = p z.2 ∧ q z.1 = q z.2 := by
  let f : X × X → ℝ := fun z => (p z.2 - p z.1) / (q z.1 - q z.2)
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (s.image f)
  refine ⟨t,fun z hz e => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at e
  by_cases b : q z.1 = q z.2
  · rw [b] at e
    exact ⟨add_right_cancel e,b⟩
  exfalso
  apply ht
  refine Finset.mem_image.mpr ⟨z,hz,?_⟩
  apply (div_eq_iff (sub_ne_zero.mpr b)).mpr
  linear_combination -e

omit [Fintype X] in
theorem finite_separator (T : Submodule ℝ (X → ℝ)) (s : Finset (X × X)) :
    ∃ p ∈ T, ∀ z ∈ s, p z.1 = p z.2 → ∀ q ∈ T, q z.1 = q z.2 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,T.zero_mem,by simp⟩
  | @insert z s _ ih =>
    obtain ⟨p,hp,h⟩ := ih
    by_cases e : ∀ q ∈ T, q z.1 = q z.2
    · refine ⟨p,hp,fun w hw g => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl|hw
      · exact e
      exact h w hw g
    push Not at e
    obtain ⟨q,hq,n⟩ := e
    obtain ⟨t,ht⟩ := perturb p q (insert z s)
    refine ⟨_,T.add_mem hp (T.smul_mem t hq),fun w hw g => ?_⟩
    have a := ht w hw g
    rcases Finset.mem_insert.mp hw with rfl|hw
    · exact (n a.2).elim
    exact h w hw a.1

theorem separator (T : Submodule ℝ (X → ℝ)) :
    ∃ p ∈ T, ∀ x y, p x = p y → ∀ q ∈ T, q x = q y := by
  obtain ⟨p,hp,h⟩ := finite_separator T Finset.univ
  exact ⟨p,hp,fun x y => h (x,y) (Finset.mem_univ _)⟩

end Slot.Toral

end Holant.Pauli

