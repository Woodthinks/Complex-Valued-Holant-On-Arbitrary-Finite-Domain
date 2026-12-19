import Holant.ClassicalNames

/-!
# Refining a control by the supports in a local list

The labels are the ranges that occur in nonzero branches, with no
global consistency test. The same formula reads the relation between
an old label and the new one, retaining every occurrence.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Conditional

variable {A X I : Type} [Fintype I] [Fintype A] [Fintype X] {E : I → Op A} {M : I → Op X}

theorem distinct_power (h : Sectors E) (k : Sectors (named M)) :
    SupportOf (right (Register.control E (fun i => M i ⊗ₖ M i)))
      (Register.control (named M) (named M)) := by
  rw [weight_of_trace]
  exact k.square.support (multiplicity E M) (fun p => (multiplicity_pos h p).ne')

def relation (M : I → Op X) (i : I) (p : Name M) : ℂ :=
  if M i = named M p then 1 else 0

omit [Fintype A] in
theorem relation_control (E : I → Op A) (M : I → Op X) :
    Reader.controlled E (named M) (relation M) = Register.control E M := by
  rw [Reader.controlled,Register.control]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : M i = 0
  · rw [hz,Matrix.kronecker_zero]
    exact Finset.sum_eq_zero fun p _ => by
      rw [relation,ite_eq_right (by rw [hz]; exact Ne.symm (named_live p)),zero_smul]
  let p : Name M := ⟨Set.rangeFactorization M i,hz⟩
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_univ _),relation,ite_eq_left (show M i = named M p from rfl),one_smul]
  · rfl
  intro q _ hqp
  rw [relation,ite_eq_right (fun he => hqp (named_injective M he.symm)),zero_smul]

variable [DecidableEq A] [DecidableEq X] [DecidableEq I]
  {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  {P : Placement C D A} {Q : Placement C D X}

structure Copied (S : Set (Gate G D)) (Q : Placement C D X) (M : I → Op X) : Prop where
  sectors : Sectors (named M)
  equality : (Q.pair Q).Allows S (Register.control (named M) (named M))

theorem copied (H : Physical S) (h : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∀ i, M i * M i = M i) (hg : (P.pair Q).Allows S (Register.control E M)) :
    Copied S Q M := by
  have k := named_sectors hp hs (projection_test H h hp hs hg)
  have hq := allows_right (fiber H h hg hg)
  have hr := right_pos (h.positive_control (M := fun i => M i ⊗ₖ M i)
    (fun i => (hp i).kronecker (hp i)))
  refine ⟨k,?_⟩
  rw [(distinct_power h k).eq_powerAt hr]
  exact H.supported_power hr hq 0

theorem copy_supports (H : Physical S) (h : Sectors E) (hp : ∀ i, (M i).PosSemidef)
    (hg : (P.pair Q).Allows S (Register.control E M)) :
    let Z := fun i => powerAt (hp i) 0
    Copied S Q Z ∧ (P.pair Q).Allows S (Reader.controlled E (named Z) (relation Z)) := by
  have ht := powered H h hp hg 0
  exact ⟨copied H h (fun _ => powerAt_pos _ _) (fun _ => by rw [powerAt_mul,zero_add]) ht,
    by rw [relation_control]; exact ht⟩

end Conditional

end Holant.Pauli

