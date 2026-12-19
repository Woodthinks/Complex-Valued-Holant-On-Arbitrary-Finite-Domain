import Holant.SixSpan

/-! One replacement at a time in an arbitrary finite multilinear map.
The tests can see the same label at many sites. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {V W X : Type}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  {S : Set V} {T : Set W} {x : V} {y : W}

variable {I : Type} [DecidableEq I]

theorem simultaneous (f : (I → V) → W)
    (hlin : ∀ i b, ∃ L : V →ₗ[ℂ] W, ∀ a, f (Function.update b i a) = L a)
    (h : ∀ b, (∀ i, b i ∈ S) → Has T (f b))
    (s : Finset I) (b : I → V) (hb : ∀ i, Has S (b i))
    (hout : ∀ i ∉ s, b i ∈ S) : Has T (f b) := by
  induction s using Finset.induction_on generalizing b with
  | empty => exact h b (fun i => hout i (notMem_empty _))
  | @insert i s _ ih =>
    obtain ⟨L,hL⟩ := hlin i b
    have he : f b = L (b i) := by simpa only [Function.update_eq_self] using hL (b i)
    rw [he]
    apply (hb i).linear L
    intro a ha
    rw [← hL]
    refine ih _ (fun j => ?_) (fun j hj => ?_)
    · by_cases e : j = i
      · subst j; rw [Function.update_self]; exact has ha
      rw [Function.update_of_ne e]
      exact hb _
    by_cases e : j = i
    · subst j; rw [Function.update_self]; exact ha
    rw [Function.update_of_ne e]
    exact hout j (by simp [e,hj])

theorem multilinear [Fintype I] (f : (I → V) → W)
    (hlin : ∀ i b, ∃ L : V →ₗ[ℂ] W, ∀ a, f (Function.update b i a) = L a)
    (h : ∀ b, (∀ i, b i ∈ S) → Has T (f b))
    {b : I → V} (hb : ∀ i, Has S (b i)) : Has T (f b) :=
  simultaneous f hlin h univ b hb (by simp)

end Holant.Six
