import Framework.StableDimension
import Framework.SlidingAlgebra
import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! Subtract a scalar with singular difference and use the stable projector. Every nonscalar slider yields a nonzero sliding nilpotent or a proper sliding idempotent. -/
set_option autoImplicit false
set_option maxHeartbeats 1180000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix Structure Chain
variable {I D : Type} [Fintype D] [DecidableEq D] {r : I → ℕ}
variable (f : (i : I) → Tensor D (r i))

variable {f} {A : Matrix D D ℂ}

theorem Centre.stable (a : Centre f A) {n : ℕ} {U : Matrix D D ℂ} (h : Stable A U n) :
    Centre f U := by
  have t : tailSpan (A ^ ·) n ≤ space f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,_,rfl⟩
    exact a.power k
  exact t h.support

structure Proper (f : (i : I) → Tensor D (r i)) (P : Matrix D D ℂ) : Prop extends Centre f P where
  idempotent : IsIdempotentElem P
  nonzero : P≠0
  not_one : P≠1

theorem projector (a : Centre f A) (t : ¬IsUnit A) (z : ¬IsNilpotent A) :
    ∃ P, Proper f P ∧ P.rank=(A^Fintype.card D).rank := by
  obtain ⟨n,U,h⟩ := exists_stable A
  have b : U*A≠0 := by
    intro k
    apply z
    rw [nil_iff,← stable_rank h,k,rank_zero]
  exact ⟨U*A,⟨(a.stable h).mul a h.comm,h.idempotent,b,
    fun q => t (IsUnit.of_mul_eq_one_right U q)⟩,stable_rank h⟩

theorem alternatives (a : Centre f A) (t : ∀ c : ℂ, A≠c • (1 : Matrix D D ℂ)) :
    (∃ N, Centre f N ∧ N≠0 ∧ IsNilpotent N) ∨ ∃ P, Proper f P := by
  let _ : Nontrivial (Matrix D D ℂ) := ⟨⟨_,_,t 0⟩⟩
  obtain ⟨c,k⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
  rw [spectrum.mem_iff,Algebra.algebraMap_eq_smul_one] at k
  have b := ((unit f).scale c).sub a
  by_cases h : IsNilpotent (c • (1 : Matrix D D ℂ)-A)
  · exact .inl ⟨_,b,sub_ne_zero.mpr (t c).symm,h⟩
  obtain ⟨P,p,_⟩ := projector b k h
  exact .inr ⟨P,p⟩

end Holant.Framework.Sliding
