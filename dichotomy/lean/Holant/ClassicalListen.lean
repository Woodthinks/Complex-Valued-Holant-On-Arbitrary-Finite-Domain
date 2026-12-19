import Holant.ClassicalObserve

/-!
# Wiring between displayed label spaces

Two observed labels on the same register can be identified by an
ordinary equality test. A collection of these identifications gives
a pullback, allowing repeated, omitted and freshly introduced labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Display

open Conditional

variable {A B X I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {E : I → Op A} {F : J → Op B} {T : K → Op X}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B} {R : Placement C D X}

omit [DecidableEq X] in
theorem overlap (H : Physical S) {M : I → Op X} {N : J → Op X}
    (h : (P.pair R).Allows S (Register.control E M))
    (k : (Q.pair R).Allows S (Register.control F N)) :
    (P.pair Q).Allows S (Reader.controlled E F (fun i j => trace (M i * N j))) := by
  rw [← Conditional.compare,workspace]
  exact (combine H h k).left

omit [DecidableEq X] in
theorem correct_element (t : Sectors T) (i : K) :
    T i * diag T (fun j => (trace (T j))⁻¹) = (trace (T i))⁻¹ • T i := by
  rw [diag,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Matrix.mul_smul,t.idem]
  intro j _ hji
  rw [Matrix.mul_smul,t.orth _ _ (Ne.symm hji),smul_zero]

theorem link [DecidableEq K] (H : Physical S) (t : Code S R T)
    (x : I → K) (y : J → K)
    (h : (P.pair R).Allows S (Register.control E (fun i => T (x i))))
    (k : (Q.pair R).Allows S (Register.control F (fun j => T (y j)))) :
    (P.pair Q).Allows S (Reader.controlled E F (fun i j => if x i = y j then 1 else 0)) := by
  have hu : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have hr : (P.pair R).Allows S (Register.control E
      (fun i => (trace (T (x i)))⁻¹ • T (x i))) := by
    have hh := h.mul (hu.pair (t.correct H))
    simp only [Register.control,Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      correct_element t.sectors] at hh
    exact hh
  have hv := overlap H hr k
  refine Eq.mp (congrArg ((P.pair Q).Allows S) (congrArg (Reader.controlled E F) ?_)) hv
  funext i j
  rw [Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
  split
  next he => rw [he,t.sectors.idem,inv_mul_cancel₀ (t.sectors.strict _).ne']
  next he => rw [t.sectors.orth _ _ he,Matrix.trace_zero,mul_zero]

theorem all (H : Physical S) (h : Code S P E) (k : Code S Q F)
    (w : K → I → J → Prop) [∀ t i j, Decidable (w t i j)]
    (g : ∀ t, (P.pair Q).Allows S
      (Reader.controlled E F (fun i j => if w t i j then 1 else 0))) :
    (P.pair Q).Allows S
      (Reader.controlled E F (fun i j => if ∀ t, w t i j then 1 else 0)) := by
  classical
  have aux (u : Finset K) : (P.pair Q).Allows S
      (Reader.controlled E F (fun i j => if ∀ t ∈ u, w t i j then 1 else 0)) := by
    induction u using Finset.induction_on with
    | empty =>
      have hr := (h.one H).pair (k.one H)
      rw [separate] at hr
      simpa using hr
    | @insert t u _ ih =>
      have hr := (g t).mul ih
      rw [controlled_mul h.sectors k.sectors] at hr
      refine Eq.mp (congrArg ((P.pair Q).Allows S) (congrArg (Reader.controlled E F) ?_)) hr
      funext i j
      by_cases ht : w t i j <;> simp [ht]
  simpa using aux Finset.univ

theorem apply_relation (H : Physical S) (h : Code S P E) (k : Code S Q F)
    (w : I → J → ℂ) (f : J → ℂ)
    (g : (P.pair Q).Allows S (Reader.controlled E F w)) (hf : Q.Allows S (diag F f)) :
    P.Allows S (diag E (fun i => ∑ j, w i j * f j)) := by
  have hr := g.mul ((h.one H).pair hf)
  rw [separate,controlled_mul h.sectors k.sectors] at hr
  simp only [one_mul] at hr
  exact count H h k hr

end Display

end Holant.Pauli

