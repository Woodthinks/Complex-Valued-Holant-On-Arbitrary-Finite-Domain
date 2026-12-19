import Holant.SharedTilt

/-! Additive substitutions and face projectors for a commuting family. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel
open Matrix Module Gauge Corners Mixing Interpolation Finset
open scoped MatrixOrder ComplexOrder Classical
variable {X Y : Type} [Fintype X] [DecidableEq X] {S : Set (Op X)}
    {U : Rot X} {p : X → ℝ}

theorem rational_tangent (h1 : 1 ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (ht : realRotate U p ∈ tangent S) (φ : ℝ →ₗ[ℚ] ℝ) :
    realRotate U (φ ∘ p) ∈ tangent S := by
  let q := Real.exp ∘ φ ∘ p
  have hv : tab (realRotate U q) ∈ cone (tab '' S) := by
    apply diagonal_from_tangent h1 hm ht
    intro n x y he
    simp only [← Complex.ofReal_sum,Complex.ofReal_inj] at he
    simp only [q,Function.comp_apply,← Complex.ofReal_prod,← Real.exp_sum,← map_sum,he]
  simpa [q,Function.comp_def] using log_tangent h1 hm (fun i => Real.exp_pos _) hv

theorem tangent_face (h1 : 1 ∈ S)
    (hm : ∀ A ∈ S, ∀ B ∈ S, A * B ∈ S)
    (ht : realRotate U p ∈ tangent S) (hp : ∀ i, 0 ≤ p i) :
    tab (rotateDiagonal U (fun i => if p i = 0 then 1 else 0)) ∈ cone (tab '' S) := by
  apply diagonal_from_tangent h1 hm ht
  intro n x y he
  simp only [← Complex.ofReal_sum,Complex.ofReal_inj] at he
  have prod (z : Fin n → X) : (∏ i, if p (z i) = 0 then (1 : ℂ) else 0) =
      if (∑ i, p (z i)) = 0 then 1 else 0 := by
    simp only [sum_eq_zero_iff_of_nonneg (fun i _ => hp (z i))]
    split_ifs with h
    · exact prod_eq_one fun i hi => by simp only [h i hi, ↓reduceIte]
    push Not at h
    obtain ⟨i,hi,hn⟩ := h
    exact prod_eq_zero hi (by simp only [hn, ↓reduceIte])
  rw [prod,prod,he]

end Holant.Channel
