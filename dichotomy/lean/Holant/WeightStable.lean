import Holant.WeightLaw
import Holant.WeightFace

/-! A face of a local tuple support cut out by its surviving projections. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight

open Finset
open scoped Classical

variable {W C D : Type} {I A : W → Type}

namespace Pattern
variable (P : Pattern C D I A) [∀ v, Fintype (I v)] [∀ v, Fintype (A v)]
    (V : ∀ v, Submodule ℝ (A v → ℝ)) (p : (Σ v,A v) → ℝ)

/-- The local splitting and conditional-expectation requirements. -/
structure Stable : Prop where
  span : ∀ v, Nonempty (I v) →
    ∃ U : I v → Submodule ℝ (A v → ℝ),
      (∀ z ∈ V v, ∃ w : I v → A v → ℝ, (∀ j, w j ∈ U j) ∧ ∑ j, w j = z) ∧
      (∀ z ∈ V v, Invariant (P.label v) (tilt (localize v p) z) U)
  atomic : ∀ v, IsEmpty (I v) → Subsingleton (A v)

variable {P V p} [Fintype D]

theorem Stable.zero (h : P.Stable V p) (hp : ∀ x, 0 < p x)
    {s : (Σ v,A v) → ℝ} (hs : s ∈ variations V)
    (hn : ∀ x, 0 ≤ s x) (v : W) (he : ∃ x : A v, s ⟨v,x⟩ = 0) (x : A v) :
    s ⟨v,x⟩ = 0 ↔ ∀ j, surviving (P.label v j) (localize v s) (P.label v j x) := by
  cases isEmpty_or_nonempty (I v) with
  | inl h0 =>
    obtain ⟨y,hy⟩ := he
    have ex := (h.atomic v h0).elim x y
    exact iff_of_true (ex.symm ▸ hy) (fun j => isEmptyElim j)
  | inr h1 =>
    obtain ⟨U,hS,hE⟩ := h.span v h1
    obtain ⟨w,hw,hw'⟩ := hS _ (hs v)
    exact local_faces (p := localize v p) (s := localize v s) (U := U)
      (fun y => hp ⟨v,y⟩) (fun y => hn ⟨v,y⟩) w hw hw'
      (fun n => hE _ ((V v).smul_mem (-(n : ℝ)) (hs v))) x

end Pattern
end Holant.Weight
