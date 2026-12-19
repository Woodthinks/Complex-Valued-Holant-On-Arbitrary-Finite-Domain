import Holant.WeightCompare
import Holant.WeightFit
import Mathlib.Data.Matrix.Mul

/-! From weak moments to a flow with identical full edge marginals. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X J D : Type} [Fintype X]

variable [Fintype J]

def adjust (l r : J → X → Prop) (w : J → ℝ) (x : X) : ℝ :=
  ∑ i, ((if l i x then w i else 0) - (if r i x then w i else 0))

def bias (l r : J → X → Prop) (p : X → ℝ) (i : J) :=
  Real.log (mass (l i) p) - Real.log (mass (r i) p)

theorem adjust_eval (l r : J → X → Prop) (w : J → ℝ) (q : X → ℝ) :
    q ⬝ᵥ adjust l r w = ∑ i, (mass (l i) q - mass (r i) q) * w i := by
  simp only [dotProduct,adjust,mul_sum,mass,sub_mul,sum_mul,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  by_cases hl : l i x <;> by_cases hr : r i x <;> simp [hl,hr]

def balanced (B : Submodule ℝ (X → ℝ)) (q : X → ℝ) := ∀ u ∈ B, q ⬝ᵥ u = 0

structure Compatible (l r : J → X → Prop) (p : X → ℝ)
    (B V : Submodule ℝ (X → ℝ)) : Prop where
  nonempty : ∀ i, (∃ x, l i x) ↔ ∃ x, r i x
  positive : ∀ x, 0 < p x
  incl : B ≤ V
  logs : ∀ z ∈ V, adjust l r (bias l r (tilt p z)) ∈ B

variable {l r : J → X → Prop} {p s q : X → ℝ} {B V : Submodule ℝ (X → ℝ)}

theorem Compatible.strong (h : Compatible l r p B V) (hs : ∀ x, 0 ≤ s x) (hv : s ∈ V)
    (hq : ∀ x, 0 ≤ q x) (he : ∀ x, s x = 0 ↔ 0 < q x)
    (hb : balanced B q) :
    ∃ m : X → ℝ, (∀ x, 0 ≤ m x) ∧ (∀ x, s x = 0 ↔ 0 < m x) ∧
      (∀ i, mass (l i) m = mass (r i) m) ∧ (∀ u ∈ V, m ⬝ᵥ u = q ⬝ᵥ u) := by
  obtain ⟨z,hz,hfit⟩ := face_fit V h.positive hq he
  let m := keep (tilt p z) s
  have moments (u) (hu : u ∈ V) : m ⬝ᵥ u = q ⬝ᵥ u :=
    sub_eq_zero.mp ((sub_dotProduct m q u).symm.trans (hfit u hu))
  have angle (n : ℕ) : m ⬝ᵥ adjust l r (bias l r (cool (tilt p z) s n)) = 0 := by
    have ht := h.logs _ (V.add_mem hz (V.smul_mem (-(n : ℝ)) hv))
    rw [tilt_sum] at ht
    exact (moments _ (h.incl ht)).trans (hb _ ht)
  have pos (x) : 0 < tilt p z x := tilt_pos h.positive z x
  refine ⟨m,?_,?_,?_,moments⟩
  · intro x
    dsimp only [m,keep]
    split; exact (pos x).le; exact le_rfl
  · intro x
    by_cases h' : s x = 0 <;> simp [m,keep,h',pos]
  have e : (fun i => mass (l i) m) = (fun i => mass (r i) m) := by
    refine log_compare (fun i => mass_limit (tilt p z) hs (l i))
      (fun i => mass_limit (tilt p z) hs (r i)) ?_ ?_
    · intro n i hne
      have hl : ∃ x, l i x := by
        by_cases ht : mass (l i) m = 0
        · exact (h.nonempty i).mpr (mass_some (fun e => hne (ht.trans e.symm)))
        exact mass_some ht
      have hp (x) : 0 < cool (tilt p z) s n x := tilt_pos pos _ x
      exact ⟨mass_pos hp hl,mass_pos hp ((h.nonempty i).mp hl)⟩
    intro n
    exact (adjust_eval _ _ (bias l r (cool (tilt p z) s n)) m).symm.trans (angle n)
  exact congrFun e

end Holant.Weight
