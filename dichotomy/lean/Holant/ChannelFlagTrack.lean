import Mathlib.RingTheory.Nullstellensatz

/-!
# Specializing a finite list of equations

A point over an extension of an algebraically closed field has a point
over the base satisfying all the same polynomial equations. We track
individual ring expressions so that matrix identities can be transferred
without choosing a syntax for them.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Extension


open MvPolynomial Finset

variable {K L I : Type} [Field K] [Field L] (φ : K →+* L) (x : I → L) (y : I → K)

def Good := ∀ p : MvPolynomial I K, eval₂ φ x p = 0 → eval y p = 0

theorem specialize [IsAlgClosed K] [Finite I] : ∃ y, Good φ x y := by
  let f := eval₂Hom φ x
  obtain ⟨m,hm,h⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top f)
  obtain ⟨z,rfl⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hm
  refine ⟨z,fun p hp => ?_⟩
  have he := h (RingHom.mem_ker.mpr (show f p = 0 from hp))
  rw [mem_vanishingIdeal_singleton_iff] at he
  simpa using he

def Tracks (a : L) (b : K) : Prop :=
  ∃ p : MvPolynomial I K, eval₂ φ x p = a ∧ eval y p = b

namespace Tracks

theorem input (i : I) : Tracks φ x y (x i) (y i) :=
  ⟨X i,by simp,by simp⟩

theorem constant (b : K) : Tracks φ x y (φ b) b :=
  ⟨C b,by simp,by simp⟩

theorem zero : Tracks φ x y 0 0 := by simpa using constant φ x y 0

theorem one : Tracks φ x y 1 1 := by simpa using constant φ x y 1

variable {φ x y} {a b : L} {c d : K}

theorem add (h : Tracks φ x y a c) (g : Tracks φ x y b d) :
    Tracks φ x y (a+b) (c+d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p+q,by rw [eval₂_add],by rw [map_add]⟩

theorem mul (h : Tracks φ x y a c) (g : Tracks φ x y b d) :
    Tracks φ x y (a*b) (c*d) := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  exact ⟨p*q,by rw [eval₂_mul],by rw [map_mul]⟩

theorem sum {J : Type} {u : J → L} {v : J → K} (s : Finset J)
    (h : ∀ j, Tracks φ x y (u j) (v j)) : Tracks φ x y (∑ j ∈ s, u j) (∑ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty]; exact zero φ x y
  | @insert j s hn ih => rw [sum_insert hn,sum_insert hn]; exact (h j).add ih

theorem prod {J : Type} {u : J → L} {v : J → K} (s : Finset J)
    (h : ∀ j, Tracks φ x y (u j) (v j)) : Tracks φ x y (∏ j ∈ s, u j) (∏ j ∈ s, v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact one φ x y
  | @insert j s hn ih => rw [prod_insert hn,prod_insert hn]; exact (h j).mul ih

theorem eq (h : Tracks φ x y a c) (g : Tracks φ x y b d) (hy : Good φ x y) (e : a = b) : c = d := by
  obtain ⟨p,rfl,rfl⟩ := h
  obtain ⟨q,rfl,rfl⟩ := g
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply hy
  change eval₂Hom φ x (p-q) = 0
  exact (map_sub _ _ _).trans (sub_eq_zero.mpr e)

end Tracks

end Extension

end Holant.Channel.Filtration