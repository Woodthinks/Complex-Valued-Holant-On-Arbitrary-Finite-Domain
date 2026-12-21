import Framework.VariableFamily
import Framework.PortLayouts

/-! Close an ordered diagram by a matching on its current boundary. Every state assignment splits into the external assignment and the internal assignments. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Substitution
open Plans

variable {D E B : Type} {F : Alphabet D}
variable (G : Diagram F B) (p : B ≃ E × Bool)

def cap : Layout F.degree G.graph.label (Fin G.edges ⊕ E) :=
  G.graph.pin.trans ((Equiv.sumCongr (Equiv.refl _) p).trans
    (Equiv.sumProdDistrib _ _ Bool).symm)

theorem cap_port (z : Fin G.edges ⊕ E → D) (v : Fin G.vertices) :
    (wiring (cap G p)).port z Empty.elim v=
      G.graph.port (z ∘ Sum.inl) (fun i => z (.inr (p i).1)) v := by
  funext j
  erw [at_port]
  unfold cap Wiring.port
  erw [Equiv.trans_apply]
  rcases G.graph.pin ⟨v,j⟩ with ⟨x,c⟩|b <;> rfl

variable [Fintype E]

def closed := Diagram.ofWiring (F := F) (wiring (cap G p))

theorem size : (closed G p).size=G.size+Fintype.card E := by
  simp [closed,Diagram.ofWiring,Diagram.size,Fintype.card_sum,Nat.add_assoc]

theorem eval [Fintype D] [DecidableEq D] [DecidableEq E] :
    Holant.partition (closed G p)=∑ z : E → D, G.eval (fun i => z (p i).1) := by
  rw [Holant.partition,closed,Diagram.eval_ofWiring,Wiring.eval,
    ← (Equiv.sumArrowEquivProdArrow (Fin G.edges) E D).symm.sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.prod_congr rfl
  intro v _
  erw [cap_port];rfl

end Holant.Framework.Substitution
