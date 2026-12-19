import Holant.SixSpan
import Holant.ClassicalPowers
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Reuse the classical finite moment theorem for vector coefficients.
A function on the distinct nonzero rates may be chosen freely. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {V W X : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  {S : Set V} {T : Set W} {x : V} {y : W}

variable {I : Type} [Fintype I]

theorem transfer (U : Submodule ℂ V) (u : I → V) (p q : I → ℂ)
    (h : ∀ n : ℕ, 0 < n → (∑ i, (p i ^ n) • u i) ∈ U)
    (zero : ∀ i, p i = 0 → q i = 0) (same : ∀ i j, p i = p j → q i = q j) :
    (∑ i, q i • u i) ∈ U := by
  by_contra hn
  obtain ⟨F,hF,he⟩ := Submodule.exists_le_ker_of_notMem hn
  have hh (n : ℕ) (hp : 0 < n) (_ : n ≤ Fintype.card I) :
      ∑ i, F (u i) * p i ^ n = 0 := by
    have ha : F (∑ i, p i ^ n • u i) = 0 := he (h n hp)
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using ha
  let g := fun x : ℂ => if hx : ∃ i, p i = x then q hx.choose else 0
  have hg : g 0 = 0 := by
    dsimp only [g]
    split
    next h => exact zero _ h.choose_spec
    rfl
  have hf (i : I) : g (p i) = q i := by
    dsimp only [g]
    have hs : ∃ j,p j = p i := ⟨i,rfl⟩
    rw [dite_eq_left hs]
    exact same _ _ hs.choose_spec
  apply hF
  simpa only [map_sum,map_smul,smul_eq_mul,hf,mul_comm] using
    ClassicalSum.moments_transfer p (fun i => F (u i)) hh g hg

end Holant.Six
