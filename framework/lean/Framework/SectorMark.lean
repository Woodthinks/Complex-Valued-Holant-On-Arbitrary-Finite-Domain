import Framework.ConnectedSum

/-! A scalar on each sector can mark any edge, including a bridge. Crossing sectors still give zero. -/
set_option autoImplicit false
set_option maxHeartbeats 1010000
noncomputable section
namespace Holant.Framework.DirectSum
open Matrix Bond Structure Realification

variable {I V E D T : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype T]
variable (f : (i : I) → Tensor D (r i)) (P : T → Matrix D D ℂ)

variable [Nonempty V] (p : Orthogonal P) (h : Resolves f P)
variable (t : Connected G) (e : E) {A : Matrix D D ℂ} {c : T → ℂ}
variable (m : ∀ i, P i*A=c i • P i)
include p t m

omit [DecidableEq V] [Fintype T] in
theorem same_piece (s : V → T)
    (z : value (weight G f) (entries G P s (Function.update (fun _ => 1) e A))≠0) :
    ∃ b, ∀ v, s v=b := by
  apply constant G (used := fun _ => False) (fun a l => t a (fun i => l i id))
  intro a _
  by_contra l
  have u : entries G P s (Function.update (fun _ => 1) e A) a=0 := by
    rw [entries,p.symm]
    by_cases k : a=e
    · subst a
      rw [Function.update_self,m,Matrix.smul_mul,p.disjoint (Ne.symm l),smul_zero]
    rw [Function.update_of_ne k,Matrix.mul_one,p.disjoint (Ne.symm l)]
  apply z
  apply Finset.sum_eq_zero
  intro w _
  rw [Finset.prod_eq_zero (Finset.mem_univ a) ?_,mul_zero]
  rw [u];rfl

include h in
theorem mark :
    trace (A*cut (weight G f) (fun _ => 1) e)=
      ∑ i, c i * value (weight G f) (fun _ => P i) := by
  rw [← update,edge_sum G f P h]
  symm
  apply Fintype.sum_of_injective (fun i (_ : V) => i)
    (fun _ _ a => congrFun a (Classical.arbitrary V))
  · intro s k
    by_contra z
    obtain ⟨b,q⟩ := same_piece G f P p t e m s z
    exact k ⟨b,(funext q).symm⟩
  intro i
  have b : entries G P (fun _ => i) (Function.update (fun _ => 1) e A)=
      Function.update (fun _ => P i) e (c i • P i) := by
    funext a
    rw [entries,p.symm]
    by_cases k : a=e
    · subst a
      rw [Function.update_self,Function.update_self,m,Matrix.smul_mul,p.idempotent]
    rw [Function.update_of_ne k,Function.update_of_ne k,Matrix.mul_one,p.idempotent]
  rw [b,update,Matrix.smul_mul,trace_smul,close _ _ e,smul_eq_mul]

end Holant.Framework.DirectSum
