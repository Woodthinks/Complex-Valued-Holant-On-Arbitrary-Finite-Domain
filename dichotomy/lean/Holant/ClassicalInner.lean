import Holant.ClassicalSectorMinor

/-!
# Comparing two controlled families

Tracing the common physical wire of two controlled arrays constructs
their entire matrix of pairwise trace products. Independent label wires
on the two sides retain all pairs of choices.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Conditional

open Register Mixing

variable {A B X I J : Type} [Fintype I] [Fintype J]
  [DecidableEq A] [DecidableEq B]
  {E : I → Op A} {F : J → Op B} {M : I → Op X} {N : J → Op X}

omit [DecidableEq A] in
theorem first :
    firstThird B (Register.control E M) =
      ∑ i, (E i ⊗ₖ (1 : Op B)) ⊗ₖ M i := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨u,v⟩,y⟩
  change Register.control E M (a,x) (u,y) * (1 : Op B) b v = _
  simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _

omit [DecidableEq B] in
theorem last :
    lastTwo A (Register.control F N) =
      ∑ j, ((1 : Op A) ⊗ₖ F j) ⊗ₖ N j := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨u,v⟩,y⟩
  change (1 : Op A) a u * Register.control F N (b,x) (v,y) = _
  simp only [Register.control,Matrix.sum_apply,Matrix.kronecker_apply,Finset.mul_sum,mul_assoc]

variable [Fintype A] [Fintype B] [Fintype X]

theorem workspace :
    firstThird B (Register.control E M) * lastTwo A (Register.control F N) =
      Register.control (fun p : I × J => E p.1 ⊗ₖ F p.2) (fun p => M p.1 * N p.2) := by
  rw [first,last,Register.control,Fintype.sum_prod_type,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

theorem compare :
    Channel.left (firstThird B (Register.control E M) * lastTwo A (Register.control F N)) =
      Reader.controlled E F (fun i j => trace (M i * N j)) := by
  rw [workspace,Register.control,Fintype.sum_prod_type]
  simp only [Reader.controlled,left_sum,left_tensor]

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D B} {T : Placement C D X}

theorem combine (H : Physical S) (h : (P.pair T).Allows S (Register.control E M))
    (k : (Q.pair T).Allows S (Register.control F N)) :
    ((P.pair Q).pair T).Allows S
      (Register.control (fun p : I × J => E p.1 ⊗ₖ F p.2) (fun p => M p.1 * N p.2)) := by
  have hp : P.Allows S 1 := Placement.allows_one H.identity H.ports
  have hq : Q.Allows S 1 := Placement.allows_one H.identity H.ports
  have hl : Placement.Order ((P.pair Q).pair T) ((P.pair T).pair Q) (across A B X) :=
    ((assoc P Q T).seq ((same P).parallel (swap Q T))).seq (assoc P T Q).inverse
  rw [← workspace]
  exact (hl.move (h.pair hq)).mul ((assoc P Q T).move (hp.pair k))

theorem compare_test (H : Physical S) (h : (P.pair T).Allows S (Register.control E M))
    (k : (Q.pair T).Allows S (Register.control F N)) :
    Reader.Pass (Reader.controlled E F (fun i j => trace (M i * N j))) := by
  apply H.positive P Q
  rw [← compare,workspace]
  exact (combine H h k).left

end Conditional

end Holant.Pauli

