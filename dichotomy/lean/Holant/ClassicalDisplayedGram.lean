import Holant.ClassicalListen

/-!
# The squared Gram test on a physical table

First compute the Gram gate using a multiplicity-corrected partial
trace. Then take its entrywise squared modulus and use the diagonal
minor theorem. This proves the unrestricted row dichotomy for every
two-way regrouping of displayed labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum
open scoped MatrixOrder ComplexOrder Kronecker

namespace Display

open Conditional

variable {A B I J : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  {E : I → Op A} {F : J → Op B}

theorem trace_gram (k : Sectors F) (u v : J → ℂ) :
    trace (diag F (fun j => star (u j)) * diag F (fun j => v j * (trace (F j))⁻¹)) =
      gram u v := by
  rw [diag_mul k,diag,Matrix.trace_sum,gram]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul,smul_eq_mul,mul_assoc,mul_assoc,
    inv_mul_cancel₀ (k.strict j).ne',mul_one,mul_comm]

variable [DecidableEq A] [DecidableEq B]
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D A} {Q : Placement C D B}
  {w : I → J → ℂ}

theorem weighted_gram (H : Physical S) (h : Code S P E) (k : Code S Q F)
    (g : (P.pair Q).Allows S (Reader.controlled E F w)) :
    (P.pair P).Allows S (Reader.controlled E E (fun i j => gram (w i) (w j))) := by
  have hr := g.mul ((h.one H).pair (k.correct H))
  rw [separate,controlled_mul h.sectors k.sectors] at hr
  simp only [one_mul] at hr
  have hl := g.adjoint H.adjoint
  rw [controlled_adj h.sectors k.sectors,as_control] at hl
  rw [as_control] at hr
  have hk := overlap H hl hr
  simp only [trace_gram k.sectors] at hk
  exact hk

theorem gram_square (H : Physical S) (h : Code S P E) (k : Code S Q F)
    (g : (P.pair Q).Allows S (Reader.controlled E F w)) :
    (P.pair P).Allows S
      (Reader.controlled E E (fun i j => (Complex.normSq (gram (w i) (w j)) : ℂ))) := by
  have hm := weighted_gram H h k g
  have ha := hm.mul (hm.adjoint H.adjoint)
  rw [controlled_adj h.sectors h.sectors,controlled_mul h.sectors h.sectors] at ha
  simp only [Complex.star_def,Complex.mul_conj] at ha
  exact ha

theorem test (H : Physical S) (h : Code S P E) (k : Code S Q F)
    (g : (P.pair Q).Allows S (Reader.controlled E F w)) :
    Gram.Test w := by
  classical
  have ht := H.positive _ _ (gram_square H h k g)
  apply Gram.test_of_split
  intro i j
  by_cases hs : gram (w i) (w j) = 0
  · exact Or.inr hs
  have hl : Live (w i) := by
    by_contra! hn
    unfold Live at hn
    push Not at hn
    exact hs (by simp [gram,hn])
  have hv : gram (w j) (w i) ≠ 0 := by rw [← Gram.conjugate]; exact star_ne_zero.mpr hs
  have hu := minors h.sectors h.sectors
    (fun _ _ => Complex.nonneg_iff.mpr ⟨Complex.normSq_nonneg _,rfl⟩) ht
    (Complex.ofReal_ne_zero.mpr (Complex.normSq_eq_zero.not.mpr (gram_self_ne hl)))
    (Complex.ofReal_ne_zero.mpr (Complex.normSq_eq_zero.not.mpr hv)) j
  apply Or.inl
  refine Gram.proportional hl hs (Gram.determinant _ _ ?_)
  apply Complex.ofReal_injective
  rwa [Complex.ofReal_mul,Complex.ofReal_mul]

end Display

end Holant.Pauli

