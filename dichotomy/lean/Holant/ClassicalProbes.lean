import Holant.ClassicalJoin

/-!
# Composing observations of registers

A displayed tuple can retain additional labels without changing its
value. The same calculus reuses the physical registers of nested
products, including products of local histories and path labels.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Display

open Conditional

variable {A B X I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B] [DecidableEq X]
  {E : I → Op A} {F : J → Op B} {T : K → Op X}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B} {R : Placement C D X}

def Reads (S : Set (Gate G D)) (P : Placement C D A) (E : I → Op A)
    (Q : Placement C D B) (F : J → Op B) (x : I → J) : Prop :=
  (P.pair Q).Allows S (Register.control E (fun i => F (x i)))

omit [DecidableEq A] [DecidableEq D] [Nonempty D] in
theorem Code.read (h : Code S P E) : Reads S P E P E id := h.copy

omit [DecidableEq A] [Fintype J] [Fintype K] in
theorem Reads.pair (H : Physical S) (h : Code S P E) {x : I → J} {y : I → K}
    (u : Reads S P E Q F x) (v : Reads S P E R T y) :
    Reads S P E (Q.pair R) (prod F T) (fun i => (x i,y i)) :=
  fiber H h.sectors u v

theorem Reads.pull (H : Physical S) (h : Code S P E) (k : Code S Q F)
    {x : I → J} (u : Reads S P E Q F x) {f : J → ℂ}
    (hf : Q.Allows S (diag F f)) : P.Allows S (diag E (fun i => f (x i))) := by
  have hg := link H k x id u k.copy
  have ht := apply_relation H h k _ f hg hf
  simpa using ht

theorem Reads.control (H : Physical S) (k : Code S Q F)
    {x : I → J} (u : Reads S P E Q F x) {U : J → Op X}
    (hg : (Q.pair R).Allows S (Register.control F U)) :
    (P.pair R).Allows S (Register.control E (fun i => U (x i))) := by
  have hu : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have hr : (P.pair Q).Allows S (Register.control E
      (fun i => (trace (F (x i)))⁻¹ • F (x i))) := by
    have hh := Placement.Allows.mul u (hu.pair (k.correct H))
    simp only [Register.control,Matrix.sum_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,
      correct_element k.sectors] at hh
    exact hh
  have hh := (swap R Q).move hg
  have he : (R.pair Q).Allows S (Register.control U F) := by
    refine Eq.mp (congrArg ((R.pair Q).Allows S) ?_) hh
    ext ⟨a,b⟩ ⟨c,d⟩
    change Register.control F U (b,a) (d,c) = _
    simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,mul_comm]
  have ht := overlap H hr he
  refine Eq.mp (congrArg ((P.pair R).Allows S) ?_) ht
  rw [Reader.controlled,Register.control]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single_of_mem (x i) (Finset.mem_univ _),Matrix.smul_mul,k.sectors.idem,
    Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ (k.sectors.strict _).ne',one_smul]
  intro j _ hj
  rw [Matrix.smul_mul,k.sectors.orth _ _ (Ne.symm hj),smul_zero,Matrix.trace_zero,zero_smul]

end Display

end Holant.Pauli

