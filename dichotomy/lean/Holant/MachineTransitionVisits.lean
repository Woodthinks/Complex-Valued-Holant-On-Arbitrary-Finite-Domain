import Holant.MachineTransitionSchedule
import Holant.MachineCycleStock

/-!
# The exact physical support test

On a valid physical tuple the choices at consecutive visits have
the same endpoint block. The last visit returns to the first block.
The chosen transition matrices compose on these labels and the
terminal predicate is precisely the ket trace test.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Tour ClassicalSum.Cycle Routing

variable {X K : Type} {n d b : ℕ}

structure Visits (X : Type) (b d : ℕ) (K : Type) (n : ℕ) where
  initial : List (Key b d K)
  options : Fin (n+1) → List (Key b d K)
  enter : X → Option (Key b d K)
  action : Fin (n+1) → X → Option (Key b d K)

namespace Visits
variable (V : Visits X b d K n)

def schedule : Schedule X b d K :=
  ⟨n+1,V.initial,V.options,V.enter,V.action⟩

def wrap (l : Fin (n+1) → Fin b) : Fin (n+2) → Fin b :=
  Fin.cons (α := fun _ => Fin b) (l 0) (fun i => l (finRotate _ i))

theorem wrap_cast (l : Fin (n+1) → Fin b) (i : Fin (n+1)) : wrap l i.castSucc = l i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change wrap l i.castSucc.succ = _
    rw [wrap,Fin.cons_succ]
    exact congrArg l (finRotate_of_lt i.isLt)

theorem wrap_last (l : Fin (n+1) → Fin b) : wrap l (Fin.last _) = l 0 := by
  change wrap l (Fin.last n).succ = _
  simp [wrap]

variable [Field K] [DecidableEq K]

theorem trace (x : X) (a : V.schedule.available x) (l : Fin (n+1) → Fin b)
    (P M : Fin (n+1) → Matrix (Fin d) (Fin d) K) (T : Fin (n+1) → Box d K)
    (p : Fin (n+1) → Prop)
    (e : V.enter x = some (l 0,l 0,Transition.Y (P 0)))
    (u : ∀ i, V.action i x = some (l i,l (finRotate _ i),T i))
    (h : ∀ i, Transition.Step (P i) (P (finRotate _ i)) (M i) (T i) (p i)) :
    V.schedule.run.test.accepts x ↔ ((∀ i, p i) → (List.ofFn M).prod.trace ≠ 0) := by
  let W := Transition.Y (P 0)
  let z := prefixKey (wrap l) W T
  have t : V.schedule.enter x = some (z 0) := by
    unfold z
    rw [prefix_enter]
    exact e
  have g (i : Fin (n+1)) : (V.schedule.action i x).bind (attach (z i.castSucc)) = some (z i.succ) := by
    change (V.action i x).bind (attach (z i.castSucc)) = _
    rw [u,Option.bind_some]
    have q := prefix_step (wrap l) W T i
    rw [wrap_cast,show wrap l i.succ = l (finRotate _ i) from Fin.cons_succ _ _ _] at q
    exact q
  refine (Schedule.computes a z t g).trans ?_
  change terminal (prefixKey (wrap l) W T (Fin.last (n+1))) = true ↔ _
  have r : wrap l 0 = l 0 := rfl
  simp only [terminal,prefixKey,r,wrap_last,segment_last,decide_eq_true_eq,true_and]
  exact Transition.closed P M T p h

end Visits

variable [Field K] [DecidableEq K]
variable (P : Pairing n) (M : End n → Matrix (Fin d) (Fin d) K)
variable (p : Tour.Path n) (V : Visits X b d K p.steps)

def Aligned (x : X) : Prop :=
  V.schedule.available x ∧
  ∃ (l : Fin (p.steps+1) → Fin b) (S : Fin (p.steps+1) → Matrix (Fin d) (Fin d) K)
    (T : Fin (p.steps+1) → Box d K),
    V.enter x = some (l 0,l 0,Transition.Y (S 0)) ∧
    (∀ i, V.action i x = some (l i,l (finRotate _ i),T i)) ∧
    ∀ i, Transition.Step (S i) (S (finRotate _ i)) (M (p.position i)) (T i)
      (P.advance (p.position i) = p.position (finRotate _ i))

theorem aligned_test {x : X} (h : Aligned P M p V x) :
    V.schedule.run.test.accepts x ↔ (p.Follows P → Guide.trace M p ≠ 0) := by
  obtain ⟨a,l,S,T,e,u,h⟩ := h
  exact V.trace x a l S (M ∘ p.position) T _ e u h

end Holant.Oracle.Transfer
