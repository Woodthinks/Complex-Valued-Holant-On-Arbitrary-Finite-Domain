import Holant.WeightSaddle
import Holant.WeightTilt

/-! Rational prices, real variation spaces and weak balance. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {X : Type} [Fintype X]

def lift (v : X → ℚ) := fun i => (v i : ℝ)

def extend (U : Submodule ℚ (X → ℚ)) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (lift '' (U : Set (X → ℚ)))

variable {U : Submodule ℚ (X → ℚ)} {q : X → ℚ}

omit [Fintype X] in
theorem lift_mem (h : q ∈ U) : lift q ∈ extend U :=
  Submodule.subset_span ⟨q,h,rfl⟩

theorem lift_balance (h : ∀ v ∈ U, q ⬝ᵥ v = 0) (u) (hu : u ∈ extend U) :
    lift q ⬝ᵥ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,hw,rfl⟩ := hv
    simpa [lift,dotProduct] using congrArg (fun x : ℚ => (x : ℝ)) (h w hw)
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add,hx,hy,zero_add]
  | smul r x _ hx => rw [dotProduct_smul,hx,smul_zero]

theorem no_gain [Nonempty X] {p : X → ℝ} (hp : ∀ x, 0 < p x)
    (h : ∀ v ∈ extend U, p ⬝ᵥ v = 0) :
    ∀ v ∈ U, ∃ i, v i ≤ 0 := by
  intro v hv
  by_contra! hn
  apply (h _ (lift_mem hv)).not_gt
  exact sum_pos (fun x _ => mul_pos (hp x) (show (0 : ℝ) < v x by exact_mod_cast hn x))
    univ_nonempty

def shifted (s t : X → ℚ) (k : ℚ) : X → ℚ := fun x => s x + t x - k

variable {s t : X → ℚ} {k : ℚ}

omit [Fintype X] in
theorem shifted_in {V : Submodule ℝ (X → ℝ)} (hs : lift s ∈ V)
    (ht : lift t ∈ V) (hc : (1 : X → ℝ) ∈ V) (k : ℚ) :
    lift (shifted s t k) ∈ V := by
  have e : lift (shifted s t k) = lift s + lift t - (k : ℝ) • (1 : X → ℝ) := by
    ext i
    simp [lift,shifted]
  rw [e]
  exact V.sub_mem (V.add_mem hs ht) (V.smul_mem _ hc)

theorem Saddle.slack_lift (h : Saddle U s t q k) (x) : 0 ≤ lift (shifted s t k) x :=
  Rat.cast_nonneg.mpr (sub_nonneg.mpr (h.slack x))

theorem Saddle.active_lift (h : Saddle U s t q k) (x) :
    lift (shifted s t k) x = 0 ↔ 0 < lift q x := by
  simp only [lift,shifted,Rat.cast_eq_zero,sub_eq_zero,h.active,Rat.cast_pos]

end Holant.Weight
