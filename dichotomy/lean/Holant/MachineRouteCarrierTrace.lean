import Holant.MachineTransitionPrimalRank
import Holant.ClassicalWalk

/-! A pure coefficient may be stored in a larger carrier than the
actual wire spin. On a closed path the reciprocal interior frames
cancel on the padded supports, including the frame at the cut in the
trace. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Transfer

open Matrix
open scoped Classical

variable {X Y K : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [Field K]

private theorem framed_path_product (n : ℕ) (M : Fin (n+1) → Matrix Y Y K)
    (U : Fin (n+2) → Matrix X Y K) (V : Fin (n+2) → Matrix Y X K)
    (support : ∀ i, V i.castSucc * U i.castSucc * M i = M i) :
    (List.ofFn fun i : Fin (n+1) => U i.castSucc * M i * V i.succ).prod =
      U 0 * (List.ofFn M).prod * V (Fin.last (n+1)) := by
  induction n with
  | zero => simp [List.ofFn_succ]
  | succ n ih =>
    let tail := List.ofFn (fun i : Fin (n+1) => M i.succ)
    have rest : (List.ofFn fun i : Fin (n+1) => U i.succ.castSucc * M i.succ * V i.succ.succ).prod =
        U (Fin.succ 0) * tail.prod * V (Fin.last (n+2)) :=
      ih (fun i => M i.succ) (fun i => U i.succ) (fun i => V i.succ) (fun i => support i.succ)
    have cancel : V (Fin.succ 0) * U (Fin.succ 0) * tail.prod = tail.prod := by
      unfold tail
      rw [List.ofFn_succ,List.prod_cons,← Matrix.mul_assoc]
      exact congrArg (· * _) (support (Fin.succ 0))
    rw [List.ofFn_succ,List.prod_cons,rest,List.ofFn_succ,List.prod_cons]
    calc
      _ = (U 0 * M 0) * ((V (Fin.succ 0) * U (Fin.succ 0)) * tail.prod) * V (Fin.last (n+2)) := by
        simp only [Matrix.mul_assoc]
        rfl
      _ = _ := by simp only [cancel,tail,Matrix.mul_assoc]

theorem framed_cycle_product {n : ℕ} (M : Fin (n+1) → Matrix Y Y K)
    (U : Fin (n+1) → Matrix X Y K) (V : Fin (n+1) → Matrix Y X K)
    (support : ∀ i, V i * U i * M i = M i) :
    (List.ofFn fun i => U i * M i * V (finRotate _ i)).prod = U 0 * (List.ofFn M).prod * V 0 := by
  let closeIndex (i : Fin (n+2)) : Fin (n+1) := ⟨i.val % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have same (i : Fin (n+1)) : closeIndex i.castSucc = i :=
    Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have next (i : Fin (n+1)) : closeIndex i.succ = finRotate _ i := by
    by_cases h : i.val < n
    · rw [finRotate_of_lt h]
      exact Fin.ext (Nat.mod_eq_of_lt (Nat.succ_lt_succ h))
    have e : i = Fin.last n := Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ i.isLt) (Nat.le_of_not_gt h))
    subst i
    rw [finRotate_last]
    exact Fin.ext (Nat.mod_self _)
  have last : closeIndex (Fin.last (n+1)) = 0 := Fin.ext (Nat.mod_self _)
  have open_path := framed_path_product n M (U ∘ closeIndex) (V ∘ closeIndex)
    (fun i => by simpa only [Function.comp_apply,same] using support i)
  simp only [Function.comp_apply,same,next,last] at open_path
  exact open_path

theorem framed_cycle_trace {n : ℕ} (M : Fin (n+1) → Matrix Y Y K)
    (U : Fin (n+1) → Matrix X Y K) (V : Fin (n+1) → Matrix Y X K)
    (support : ∀ i, V i * U i * M i = M i) :
    (List.ofFn fun i => U i * M i * V (finRotate _ i)).prod.trace = (List.ofFn M).prod.trace := by
  have cancel : V 0 * U 0 * (List.ofFn M).prod = (List.ofFn M).prod := by
    rw [List.ofFn_succ,List.prod_cons,← Matrix.mul_assoc,support]
  rw [framed_cycle_product M U V support,Matrix.trace_mul_comm,← Matrix.mul_assoc,cancel]

theorem projective_framed_cycle_nonzero {n : ℕ} (M : Fin (n+1) → Matrix Y Y K)
    (U : Fin (n+1) → Matrix X Y K) (V : Fin (n+1) → Matrix Y X K)
    (N : Fin (n+1) → Matrix X X K) (support : ∀ i, V i * U i * M i = M i)
    (projective : ∀ i, ∃ c : K, c ≠ 0 ∧ N i = c • (U i * M i * V (finRotate _ i))) :
    (List.ofFn N).prod.trace ≠ 0 ↔ (List.ofFn M).prod.trace ≠ 0 := by
  rw [trace_of_projective_steps _ _ projective,framed_cycle_trace M U V support]

end Holant.Oracle.Transfer
