import Holant.Regular

/-! Polynomial dependence in each slot suffices to pass an independent family of arguments to the algebraic closure. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Bundles
open Interpolation

variable {I J K : Type} [Fintype I] [DecidableEq I]

theorem separate {S : I → Set (J → ℂ)} {T : Set (K → ℂ)}
    (f : (I → J → ℂ) → K → ℂ)
    (reg : ∀ x i k, Regular (fun v => f (Function.update x i v) k))
    (start : ∀ x, (∀ i, x i ∈ S i) → f x ∈ hull T)
    (u : I → J → ℂ) (h : ∀ i, u i ∈ hull (S i)) : f u ∈ hull T := by
  suffices ∀ s : Finset I, ∀ x, (∀ i ∈ s, x i ∈ hull (S i)) →
      (∀ i ∉ s, x i ∈ S i) → f x ∈ hull T by
    exact this Finset.univ u (fun i _ => h i) (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x _ e => start x (fun i => e i (Finset.notMem_empty _))
  | @insert i s n ih =>
    intro x a b
    have p : f (Function.update x i (x i)) ∈ hull T := by
      refine hull_substitution (f := fun v => f (Function.update x i v)) (reg x i) ?_
        (a i (Finset.mem_insert_self ..))
      intro v k
      apply ih
      · intro j hj
        rw [Function.update_of_ne (show j≠i by rintro rfl;contradiction)]
        exact a j (Finset.mem_insert_of_mem hj)
      intro j hj
      by_cases e : j=i
      · subst j;simpa using k
      rw [Function.update_of_ne e]
      exact b j (by simp [e,hj])
    simpa using p

end Holant.Framework.Bundles
