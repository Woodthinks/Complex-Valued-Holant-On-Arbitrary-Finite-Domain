import Holant.WeightLaw

/-! Normalizing an optimal solution at every vertex with a common scalar. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}

theorem mass_div {X : Type} [Fintype X] (p : X → ℝ) (l : X → Prop) (b : ℝ) :
    mass l (fun x => p x / b) = mass l p / b := by
  rw [mass,mass,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp [div_eq_mul_inv]

theorem marginal_positive {X : Type} [Fintype X] (ℓ : X → D)
    {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (d : D) :
    0 < marginal ℓ p d ↔ ∃ x, ℓ x = d ∧ 0 < p x := by
  constructor
  · intro h
    obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
    by_cases e : ℓ x = d
    · simp only [e,ite_true] at hx
      exact ⟨x,e,lt_of_le_of_ne (hp x) (Ne.symm hx)⟩
    simp [e] at hx
  rintro ⟨x,rfl,hx⟩
  exact hx.trans_le (point_le _ _ hp x)

namespace Pattern
variable (P : Pattern C D I A)
    [Fintype W] [∀ v, Fintype (A v)] [∀ v, Fintype (I v)]
    (L : C → Submodule ℚ (D → ℚ)) (s : (Σ v,A v) → ℚ)

structure Flow (m : (Σ v,A v) → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ m x
  total : ∀ v, volume m v = 1
  equal : ∀ i, mass (P.side false i) m = mass (P.side true i) m

def survives (m : (Σ v,A v) → ℝ) (c : C) (d : D) :=
  0 < mass (P.side false (c,d)) m

variable {P L s} {m : (Σ v,A v) → ℝ}

omit [∀ v, Fintype (I v)] in
theorem Flow.observed (h : P.Flow m) (v : W) (i : I v) (d : D) :
    P.survives m (P.pin ⟨v,i⟩).1 d ↔
    ∃ x, P.label v i x = d ∧ 0 < m ⟨v,x⟩ := by
  let a := P.pin ⟨v,i⟩
  have e : mass (P.side false (a.1,d)) m = mass (P.side a.2 (a.1,d)) m := by
    cases a.2
    · rfl
    exact h.equal _
  unfold survives
  change 0 < mass (P.side false (a.1,d)) m ↔ _
  rw [e]
  have he : P.side a.2 (a.1,d) = P.atPort ⟨v,i⟩ d := by
    simp [side,a]
  rw [he,P.port_mass]
  exact marginal_positive _ (fun y => h.nonneg ⟨v,y⟩) _

omit [∀ v, Fintype (I v)] in
theorem Flow.exists (h : P.Flow m) (v : W) : ∃ x, 0 < m ⟨v,x⟩ := by
  have e := h.total v
  unfold volume at e
  obtain ⟨x,_,hx⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne one_ne_zero)
  exact ⟨x,lt_of_le_of_ne (h.nonneg _) (Ne.symm hx)⟩

theorem normalize [Nonempty W] {t : (Σ v,A v) → ℚ} {k : ℚ}
    (h : Optimal (P.side false) (P.side true) (P.moves L) s t k m) :
    ∃ n, P.Flow n ∧ ∀ i, s i + t i = k ↔ 0 < n i := by
  let w := Classical.choice ‹Nonempty W›
  let b := volume m w
  have hb : 0 < b := P.volume_pos L m h.balance h.mass w
  refine ⟨fun x => m x / b,⟨fun x => div_nonneg (h.nonneg x) hb.le,?_,?_⟩,?_⟩
  · intro v
    unfold volume
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_eq_one_iff_eq hb.ne').mpr (P.volume_eq L m h.balance v w)
  · intro i
    rw [mass_div,mass_div,h.equal]
  intro i
  rw [h.active,lt_div_iff₀ hb,zero_mul]

end Pattern
end Holant.Weight
