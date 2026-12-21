import Framework.PatternChange
import Framework.Connected
import Framework.Insertion

/-! Expanding a sum of label tensors in the presence of arbitrary edge insertions. Each vertex chooses its own summand, including at loops and parallel edges. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.DirectSum
open Incidence Matrix Bond Structure Realification

variable {I V E D T : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable [Fintype D] [DecidableEq D] [Fintype T]
variable (f : (i : I) → Tensor D (r i)) (P : T → Matrix D D ℂ)

def Resolves := ∀ i, f i=∑ t, change f (P t) i

def factor (M : E → Matrix D D ℂ) (u : E × Bool) := if u.2 then 1 else M u.1

def tagged (s : V → T) (U : E × Bool → Matrix D D ℂ) (u : E × Bool) :=
  P (s (owner G u))*U u

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq D] in
theorem sum_label (h : Resolves f P) (U : E × Bool → Matrix D D ℂ)
    (v : V) (z : Fin (r (G.label v)) → D) :
    labels G f U v z=∑ t, localize (f (G.label v)) (fun j => P t*U (ports G ⟨v,j⟩)) z := by
  simp_rw [← composite]
  unfold labels
  conv_lhs => rw [h]
  unfold localize Bond.change
  simp only [Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

omit [DecidableEq D] in
theorem expand (h : Resolves f P) (U : E × Bool → Matrix D D ℂ) :
    (indexed G).eval (labels G f U) Empty.elim=
      ∑ s : V → T, (indexed G).eval (labels G f (tagged G P s U)) Empty.elim := by
  unfold Wiring.eval
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  unfold Wiring.term
  simp_rw [sum_label G f P h U]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.prod_congr rfl fun v _ => ?_
  simp only [labels,tagged,owner,Equiv.symm_apply_apply,indexed,id_eq]

end Holant.Framework.DirectSum
