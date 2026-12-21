import Framework.BondTags
import Framework.SectorSum

/-! Expansion at all edges into ordinary vertex tensors. The coefficient with all core tags is exactly the value of the smaller equality-coordinate alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 1190000
noncomputable section
namespace Holant.Framework.Reached
open Matrix Bond Structure Incidence
variable {I V E D : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype D] [DecidableEq D] [Fintype V] [Fintype E] [DecidableEq E]
variable (f : (i : I) → Tensor D (r i)) {W : Submodule ℂ (D → ℂ)} {n : ℕ} (u : Frame W n)

def boundary (c : E → Choice) (p : E × Bool) := u.side (c p.1) p.2
def tags (c : E → Choice) (p : E × Bool) := tag (c p.1) p.2

def summand (c : E → Choice) := (indexed G).eval (labels G f (boundary u c)) Empty.elim

theorem expand : G.eval f Empty.elim=∑ c, summand G f u c := by
  have e (c : E → Choice) :
      summand G f u c=value (weight G f) (fun a => u.edge (c a)) := by
    simp only [summand,exchange,boundary,u.ends]
  simp only [as_bonds G f,e,value]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Finset.mul_sum,← Fintype.prod_sum (fun (a : E) (j : Choice) => u.edge j (w (a,false)) (w (a,true)))]
  apply congrArg (weight G f w * ·)
  apply Finset.prod_congr rfl
  intro a _
  rw [← Matrix.sum_apply,u.identity]

theorem present (c : E → Choice) (h : summand G f u c≠0) (v : V) :
    labels G f (boundary u c) v≠0 := by
  obtain ⟨w,_,t⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold Wiring.term at t
  have z := Finset.prod_ne_zero_iff.mp t v (Finset.mem_univ _)
  intro k
  exact z (congrFun k ((indexed G).port w Empty.elim v))

theorem primary :
    summand G f u (fun _ => .inl true)=G.eval (change f u.H) Empty.elim := by
  rw [summand,exchange,transfer]
  simp only [boundary,u.ends]
  rfl

end Holant.Framework.Reached
