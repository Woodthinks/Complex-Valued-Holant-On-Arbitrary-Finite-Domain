import Holant.ManySites

/-!
# The exact positive branch at a fixed input

The incidences are those of the input instance, with the original
local arities. Neither the number of sites nor any alphabet is enlarged.
-/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Pauli
variable {D : Type} [DecidableEq D] [Fintype D] [Nonempty D] {F : Alphabet D}
  {G : Instance F}

abbrev Description (R : Representative G) := Sites (start R.val) (Arity G) (fun _ => D)

theorem Representative.contract (R : Representative G) (H : Physical (start R.val))
    (hn : R.val ≠ 0) :
    ∃ (c : ℂ) (N : Description R), c ≠ 0 ∧ IsAlgebraic ℚ c ∧
      (∀ v x, IsAlgebraic ℚ (N.ket v x)) ∧
      N.σ = Local.other (ends G) ∧ partition G = c * N.value := by
  obtain ⟨p⟩ := R.product hn
  exact ⟨p.scale,p.sites hn R.balanced H,p.live,p.scale_alg,p.ket_alg,rfl,
    R.exact.symm.trans (p.value hn R.balanced H).symm⟩

theorem Whole.contract (H : Whole F) (G : Instance F) :
    partition G = 0 ∨ ∃ (R : Representative G) (c : ℂ) (N : Description R),
      Physical (start R.val) ∧ c ≠ 0 ∧ IsAlgebraic ℚ c ∧
      (∀ v x, IsAlgebraic ℚ (N.ket v x)) ∧
      N.σ = Local.other (ends G) ∧ partition G = c * N.value := by
  obtain ⟨R⟩ := representative_exists G
  by_cases h : R.val = 0
  · left; rw [← R.exact,h,Matrix.trace_zero]
  obtain ⟨c,N,e⟩ := R.contract (H G R) h
  exact Or.inr ⟨R,c,N,H G R,e⟩

end Holant.Many
