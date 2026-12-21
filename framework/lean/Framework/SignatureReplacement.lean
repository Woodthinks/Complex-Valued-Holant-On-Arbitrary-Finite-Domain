import Framework.SealWires
import Framework.States

/-! A family of ordinary gadgets gives a simultaneous replacement on all vertices. This version permits a common injection of the state space and proves a linear bound from one size per label. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Substitution
open Structure

variable {D L I V E : Type} {r : I → ℕ} {K : Alphabet L}
variable (G : Wiring r V E Empty) (T : (i : I) → Diagram K (Fin (r i)))
variable [Fintype V] [DecidableEq V] [Fintype E]

def replace : Instance K :=
  closed (gather (fun v => T (G.label v))) (Bond.ports G)

omit [DecidableEq V] in
theorem replacement_size :
    (replace G T).size=(∑ v, (T (G.label v)).size)+Fintype.card E := by
  obtain ⟨u,v⟩ := gather_size (fun i => T (G.label i))
  rw [replace,size]
  simp only [Diagram.size,u,v,Finset.sum_add_distrib]

theorem replacement_value [DecidableEq E] [Fintype L] [DecidableEq L] :
    Holant.partition (replace G T)=G.eval (fun i => (T i).eval) Empty.elim := by
  rw [replace,eval]
  apply Finset.sum_congr rfl
  intro z _
  rw [gather_eval]
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg ((T (G.label v)).eval)
  exact funext fun j => (Bond.endpoint G z v j).symm

variable [Fintype L] [DecidableEq L] [Fintype D] [DecidableEq D]
variable (f : (i : I) → Tensor D (r i)) (e : D ↪ L)

theorem simulate [DecidableEq E] (h : ∀ i, (T i).eval=Bond.change f (States.inclusion e) i) :
    Holant.partition (replace G T)=G.eval f Empty.elim := by
  rw [replacement_value,funext h]
  exact States.zero_extension f G e

end Holant.Framework.Substitution
