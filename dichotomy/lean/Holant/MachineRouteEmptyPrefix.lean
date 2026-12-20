import Holant.MachineTransitionLocal

/-! Once an unavailable formal slot makes an option menu empty, every
later route prefix has an empty catalog. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section

namespace Holant.Oracle.Routing.Plan
open Classical

variable {X A : Type} [DecidableEq A] (P : Plan X A)

theorem levels_empty_after_initial (empty : P.initial = []) (n : ℕ) : P.levels n = [] := by
  induction n with
  | zero => simp [levels,empty]
  | succ n ih =>
    simp only [levels,ih,List.flatMap_nil,List.dedup_nil]
    split <;> rfl

theorem names_empty_after_initial (empty : P.initial = []) (i : Fin (P.steps+1)) :
    P.names i = [] := levels_empty_after_initial P empty i.val

theorem levels_empty_after_step (i : Fin P.steps) (empty : ∀ x,P.next i x = [])
    (n : ℕ) (after : i.val < n) : P.levels n = [] := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases first : n = i.val
    · subst n
      simp [levels,i.isLt,empty]
    · have previous : i.val < n := by omega
      simp only [levels,ih previous,List.flatMap_nil,List.dedup_nil]
      split <;> rfl

theorem names_empty_after_step (i : Fin P.steps) (empty : ∀ x,P.next i x = [])
    (j : Fin (P.steps+1)) (after : i.val < j.val) : P.names j = [] :=
  levels_empty_after_step P i empty j.val after

/-- Two plans with the same starts and same transitions through a given
step enumerate identical prefix catalogs through that step. -/
theorem levels_agree_through {Y : Type} (Q : Plan Y A) (m : ℕ)
    (leftBound : m ≤ P.steps) (rightBound : m ≤ Q.steps)
    (initial : P.initial = Q.initial)
    (next : ∀ k (hk : k < m) (a : A),
      P.next ⟨k,hk.trans_le leftBound⟩ a = Q.next ⟨k,hk.trans_le rightBound⟩ a)
    (j : ℕ) (bound : j ≤ m) : P.levels j = Q.levels j := by
  induction j with
  | zero => simp [levels,initial]
  | succ j ih =>
    have lt : j < m := by omega
    have hl : j < P.steps := lt.trans_le leftBound
    have hr : j < Q.steps := lt.trans_le rightBound
    simp only [levels,hl,hr,dite_eq_left]
    rw [ih (by omega)]
    congr 2
    funext a
    exact next j lt a

theorem names_agree_through {Y : Type} (Q : Plan Y A) (m : ℕ)
    (leftBound : m ≤ P.steps) (rightBound : m ≤ Q.steps)
    (initial : P.initial = Q.initial)
    (next : ∀ k (hk : k < m) (a : A),
      P.next ⟨k,hk.trans_le leftBound⟩ a = Q.next ⟨k,hk.trans_le rightBound⟩ a)
    (i : Fin (P.steps+1)) (j : Fin (Q.steps+1)) (same : i.val = j.val) (bound : i.val ≤ m) :
    P.names i = Q.names j := by
  unfold names
  rw [← same]
  exact levels_agree_through P Q m leftBound rightBound initial next i.val bound
end Holant.Oracle.Routing.Plan

namespace Holant.Oracle.Transfer.Schedule
open Oracle.Routing
open scoped Classical

variable {X K : Type} [Field K] [DecidableEq K] {b d : ℕ}
  (S : Schedule X b d K)

theorem names_empty_after_option (i : Fin S.steps) (empty : S.options i = [])
    (j : Fin (S.steps+1)) (after : i.val < j.val) : S.run.names j = [] := by
  apply Plan.names_empty_after_step S.run i _ j after
  intro key
  simp [run,empty]

end Holant.Oracle.Transfer.Schedule
