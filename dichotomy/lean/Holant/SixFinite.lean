import Holant.Regular

/-! Membership in the algebraic closure of a finite cover can be
localized to one member, without uniform degree estimates. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Interpolation
open scoped Classical
variable {I J K : Type}

theorem locate [Fintype J] {S : Set (I → ℂ)} {x : I → ℂ} (h : x ∈ hull S)
    (U : J → Set (I → ℂ)) (hu : ∀ y ∈ S, ∃ j, y ∈ U j) :
    ∃ j, x ∈ hull (U j) := by
  by_contra! hn
  have he (j : J) : ∃ P : MvPolynomial I ℂ,
      (∀ v ∈ U j, MvPolynomial.eval v P = 0) ∧ MvPolynomial.eval x P ≠ 0 := by
    by_contra! hg
    exact hn j fun P hp => hg P hp
  choose p hp hx using he
  have hh : MvPolynomial.eval x (∏ j, p j) = 0 := by
    apply h
    intro y hy
    obtain ⟨j,hj⟩ := hu y hy
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (hp j y hj)
  rw [map_prod] at hh
  exact (Finset.prod_ne_zero_iff.mpr fun j _ => hx j) hh

end Holant.Six
