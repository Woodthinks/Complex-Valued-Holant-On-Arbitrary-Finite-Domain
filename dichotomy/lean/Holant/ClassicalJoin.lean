import Holant.ClassicalListen

/-!
# Joining independent label spaces

An observation on either register extends to the pair. This makes
the split-test argument independent of the tuple bracketing used in
the formal table calculus.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Display

open Conditional

variable {A B X I J : Type} [Fintype I] [Fintype J]
  [Fintype A] [Fintype B] [Fintype X] [DecidableEq A] [DecidableEq B]
  {E : I → Op A} {F : J → Op B}
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B} {R : Placement C D X}

omit [DecidableEq A] [DecidableEq B] in
theorem Code.pair (h : Code S P E) (k : Code S Q F) :
    Code S (P.pair Q) (prod E F) := by
  refine ⟨prod_sectors h.sectors k.sectors,?_⟩
  have he := (interleave P Q P Q).move (h.copy.pair k.copy)
  refine Eq.mp (congrArg (((P.pair Q).pair (P.pair Q)).Allows S) ?_) he
  ext ⟨⟨a,b⟩,⟨u,v⟩⟩ ⟨⟨c,d⟩,⟨w,z⟩⟩
  change Register.control E E (a,u) (c,w) * Register.control F F (b,v) (d,z) = _
  simp only [Register.control,prod,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.kronecker_apply,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

variable [DecidableEq D] [Nonempty D]

omit [DecidableEq A] [Fintype A] [Fintype X] in
theorem keep_left (H : Physical S) (k : Code S Q F) {U : I → Op X}
    (h : (P.pair R).Allows S (Register.control E U)) :
    ((P.pair Q).pair R).Allows S (Register.control (prod E F) (fun p => U p.1)) := by
  have hl : Placement.Order ((P.pair Q).pair R) ((P.pair R).pair Q)
      (Mixing.across _ _ _) :=
    ((assoc _ _ _).seq ((same _).parallel (swap _ _))).seq (assoc _ _ _).inverse
  have he := hl.move (h.pair (k.one H))
  refine Eq.mp (congrArg (((P.pair Q).pair R).Allows S) ?_) he
  rw [diag_one]
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  change Register.control E U (a,x) (c,y) * (∑ j, F j) b d = _
  simp only [Register.control,prod,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.kronecker_apply,Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [DecidableEq B] [Fintype B] [Fintype X] in
theorem keep_right (H : Physical S) (h : Code S P E) {U : J → Op X}
    (k : (Q.pair R).Allows S (Register.control F U)) :
    ((P.pair Q).pair R).Allows S (Register.control (prod E F) (fun p => U p.2)) := by
  have he := (assoc P Q R).move ((h.one H).pair k)
  refine Eq.mp (congrArg (((P.pair Q).pair R).Allows S) ?_) he
  rw [diag_one]
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  change (∑ i, E i) a c * Register.control F U (b,x) (d,y) = _
  simp only [Register.control,prod,Fintype.sum_prod_type,Matrix.sum_apply,
    Matrix.kronecker_apply,Finset.sum_mul_sum,mul_assoc]

end Display

end Holant.Pauli

