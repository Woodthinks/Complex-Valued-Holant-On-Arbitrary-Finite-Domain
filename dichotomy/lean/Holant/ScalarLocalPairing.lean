import Holant.ScalarTypedCycles

/-! Enumerating local pure pairs induces the other matching on the same
wire ends. Each local coefficient is used once, with its transpose in
the reverse orientation. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

namespace Holant.Oracle.Tour.Pairing
open Matrix ClassicalSum.Cycle
open scoped Classical

variable {α K : Type} {n : ℕ} (e : α × Bool ≃ End n)

def fromEnds : Pairing n where
  join s := e ((e.symm s).1, !(e.symm s).2)
  twice s := by
    rw [e.symm_apply_apply,Bool.not_not]
    exact e.apply_symm_apply s
  distinct s := by
    intro h
    have h₀ := e.injective (h.trans (e.apply_symm_apply s).symm)
    have h₁ := congrArg Prod.snd h₀
    cases h : (e.symm s).2 <;> simp [h] at h₁

@[simp] theorem fromEnds_join (p : α) (b : Bool) :
    (fromEnds e).join (e (p,b)) = e (p,!b) := by
  change e ((e.symm (e (p,b))).1,!(e.symm (e (p,b))).2) = _
  rw [e.symm_apply_apply]

def positive (s : End n) : Prop := (e.symm s).2 = false

theorem positive_join (s : End n) :
    positive e ((fromEnds e).join s) ↔ ¬ positive e s := by
  obtain ⟨⟨p,b⟩,rfl⟩ := e.surjective s
  rw [fromEnds_join,positive,positive,e.symm_apply_apply,e.symm_apply_apply]
  cases b <;> simp

variable {D : Fin n → Type}
  (M : ∀ p : α, Matrix (D (e (p,false)).1) (D (e (p,true)).1) K)

def pairEntries : ∀ s : End n, Matrix (D s.1) (D ((fromEnds e).join s).1) K :=
  (Equiv.piCongrLeft (fun s : End n => Matrix (D s.1) (D ((fromEnds e).join s).1) K) e)
    (fun ⟨p,b⟩ => match b with
      | false => (congrArg (fun t : End n => Matrix (D (e (p,false)).1) (D t.1) K)
          (fromEnds_join e p false)).mpr (M p)
      | true => (congrArg (fun t : End n => Matrix (D (e (p,true)).1) (D t.1) K)
          (fromEnds_join e p true)).mpr (M p)ᵀ)

theorem pairEntries_at (x : ∀ j, D j) (p : α) (b : Bool) :
    pairEntries e M (e (p,b)) (x (e (p,b)).1) (x ((fromEnds e).join (e (p,b))).1) =
      M p (x (e (p,false)).1) (x (e (p,true)).1) := by
  have aux (j : Fin n) (s t : End n) (h : s = t) (T : Matrix (D j) (D t.1) K) :
      (congrArg (fun u : End n => Matrix (D j) (D u.1) K) h).mpr T (x j) (x s.1) =
        T (x j) (x t.1) := by
    subst t
    rfl
  unfold pairEntries
  rw [Equiv.piCongrLeft_apply_apply]
  cases b
  · exact aux _ _ _ (fromEnds_join e p false) (M p)
  · exact aux _ _ _ (fromEnds_join e p true) (M p)ᵀ

theorem pairEntries_forward_heq (p : α) :
    HEq (pairEntries e M (e (p,false))) (M p) := by
  unfold pairEntries
  rw [Equiv.piCongrLeft_apply_apply]
  exact cast_heq _ _

theorem pairEntries_backward_heq (p : α) :
    HEq (pairEntries e M (e (p,true))) (M p)ᵀ := by
  unfold pairEntries
  rw [Equiv.piCongrLeft_apply_apply]
  exact cast_heq _ _

theorem pairEntries_swap (x : ∀ j, D j) (s : End n) :
    pairEntries e M ((fromEnds e).join s) (x ((fromEnds e).join s).1)
      (x ((fromEnds e).join ((fromEnds e).join s)).1) =
        pairEntries e M s (x s.1) (x ((fromEnds e).join s).1) := by
  obtain ⟨⟨p,b⟩,rfl⟩ := e.surjective s
  have hr (s t : End n) (h : s = t) :
      pairEntries e M s (x s.1) (x ((fromEnds e).join s).1) =
        pairEntries e M t (x t.1) (x ((fromEnds e).join t).1) := congrArg (fun u => pairEntries e M u (x u.1) (x ((fromEnds e).join u).1)) h
  rw [hr _ _ (fromEnds_join e p b),pairEntries_at,pairEntries_at]

variable [Fintype α] [∀ j, Fintype (D j)] [Field K]

theorem fromEnds_trace (h : ∀ p : α, Fintype.card (D (e (p,false)).1) = Fintype.card (D (e (p,true)).1)) :
    ∃ dim : ∀ i, Fintype.card (D i) = Fintype.card (D ((fromEnds e).cycleMap i)),
      (∑ x : ∀ i, D i, ∏ p, M p (x (e (p,false)).1) (x (e (p,true)).1)) =
        Walk.product (List.ofFn (typedWalk (fromEnds e).cycleMap dim ((fromEnds e).orientedMatrix (pairEntries e M)))) := by
  have hdim (s : End n) :
      Fintype.card (D s.1) = Fintype.card (D ((fromEnds e).join s).1) := by
    obtain ⟨⟨p,b⟩,rfl⟩ := e.surjective s
    rw [fromEnds_join]
    cases b
    · exact h p
    · exact (h p).symm
  refine ⟨(fromEnds e).dimension_along hdim,?_⟩
  rw [← typed_pair_trace_formula (fromEnds e) (pairEntries e M) hdim (positive e) (positive_join e)
    (pairEntries_swap e M)]
  apply Finset.sum_congr rfl
  intro x _
  let f : α ≃ {s // positive e s} := {
    toFun p := ⟨e (p,false), by rw [positive,e.symm_apply_apply]⟩
    invFun s := (e.symm s.val).1
    left_inv p := congrArg Prod.fst (e.symm_apply_apply (p,false))
    right_inv s := Subtype.ext (by
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Prod.ext rfl s.property.symm) }
  exact Fintype.prod_equiv f _ _ (fun p => (pairEntries_at e M x p false).symm)

end Holant.Oracle.Tour.Pairing
