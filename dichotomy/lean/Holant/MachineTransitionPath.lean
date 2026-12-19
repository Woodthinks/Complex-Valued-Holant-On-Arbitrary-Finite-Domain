import Holant.MachineTransitionLaws
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Chains and closed routes

The matrix product is taken in visit order. Supports may change at
every step. The cyclic result refers to the trace of the original
coefficient product, without taking an absolute square.
-/

set_option autoImplicit false
namespace Holant.ClassicalSum.Cycle.Transition
open Matrix

variable {X K : Type} [Field K] [Fintype X] [DecidableEq X] {n : ℕ}

theorem chain (P : Fin (n+2) → Matrix X X K)
    (M : Fin (n+1) → Matrix X X K) (T : Fin (n+1) → MapOn X K) (p : Fin (n+1) → Prop)
    (h : ∀ i, Step (P i.castSucc) (P i.succ) (M i) (T i) (p i)) :
    Step (P 0) (P (Fin.last _)) (List.ofFn M).prod (List.ofFn T).prod (∀ i, p i) := by
  induction n with
  | zero =>
    rw [Fin.forall_fin_one]
    simpa using h 0
  | succ n ih =>
    have a := ih (fun i => P i.succ) (fun i => M i.succ)
      (fun i => T i.succ) (fun i => p i.succ) (fun i => h i.succ)
    rw [Fin.forall_fin_succ,List.ofFn_succ (f := M),List.ofFn_succ (f := T),List.prod_cons,List.prod_cons]
    exact (h 0).comp a

theorem closed (P M : Fin (n+1) → Matrix X X K)
    (T : Fin (n+1) → MapOn X K) (p : Fin (n+1) → Prop)
    (h : ∀ i, Step (P i) (P (finRotate _ i)) (M i) (T i) (p i)) :
    partialTrace (Y (P 0) * (List.ofFn T).prod) ≠ 0 ↔
      ((∀ i, p i) → (List.ofFn M).prod.trace ≠ 0) := by
  let L : Fin (n+2) → Matrix X X K := Fin.cons (α := fun _ => Matrix X X K) (P 0) (fun i => P (finRotate _ i))
  have e (i : Fin (n+1)) : L i.castSucc = P i := by
    cases i using Fin.cases with
    | zero => rfl
    | succ i =>
      change (Fin.cons (α := fun _ => Matrix X X K) (P 0)
        (fun j => P (finRotate _ j)) i.castSucc.succ) = _
      rw [Fin.cons_succ]
      exact congrArg P (finRotate_of_lt i.isLt)
  have t := chain L M T p (fun i => by
    rw [e,show L i.succ = P (finRotate _ i) from Fin.cons_succ _ _ _]
    exact h i)
  have b : L (Fin.last _) = P 0 := by
    change L (Fin.last n).succ = _
    simp [L]
  rw [b,show L 0 = P 0 from rfl] at t
  rw [t.anchor]
  exact t.terminal

end Holant.ClassicalSum.Cycle.Transition
