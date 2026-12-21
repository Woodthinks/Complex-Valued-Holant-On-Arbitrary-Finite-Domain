import Framework.ConnectedSum

/-! The actual transfer obtained by opening a nonbridge commutes with every summand projection. The trace against one projection reads that summand, including its phase. -/
set_option autoImplicit false
set_option maxHeartbeats 1010000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure

variable {I V E D T : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype T]
variable (f : (i : I) → Tensor D (r i)) (P : T → Matrix D D ℂ)

variable [Nonempty V] (p : Orthogonal P) (h : Resolves f P)
variable (e : E) (t : Nonbridge G e)
include p h t

theorem commutes (i : T) :
    Commute (P i) (cut (weight G f) (fun _ => 1) e) := by
  apply Bond.trace_ext
  intro X
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.trace_mul_cycle X (cut _ _ _) (P i),
    marked G f P p h e t,marked G f P p h e t]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases k : i=j
  · subst j
    rw [← Matrix.mul_assoc,Matrix.mul_assoc (P i * X),p.idempotent,← Matrix.mul_assoc (P i) (P i),
      p.idempotent]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (P j * X),p.disjoint k,Matrix.mul_zero,
    ← Matrix.mul_assoc (P j) (P i),p.disjoint (Ne.symm k)]
  simp only [Matrix.zero_mul]

theorem select (i : T) :
    trace (P i * cut (weight G f) (fun _ => 1) e)=value (weight G f) (fun _ => P i) := by
  rw [marked G f P p h e t,Fintype.sum_eq_single i]
  · rw [p.idempotent,p.idempotent,close _ _ e]
  intro j k
  rw [p.disjoint k,Matrix.zero_mul,Matrix.zero_mul,trace_zero]

end Holant.Framework.DirectSum
