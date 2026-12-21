import Framework.Spaces

/-! An ordered family of different ordinary diagrams can be glued into independent blocks. The boundary type and arity can vary from vertex to vertex. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Substitution


variable {D I : Type} {B : I → Type} {F : Alphabet D} (G : (i : I) → Diagram F (B i))

def pack : Wiring F.degree (Σ i, Fin (G i).vertices) (Σ i, Fin (G i).edges) (Σ i, B i) where
  label v := (G v.1).graph.label v.2
  pin :=
    (Equiv.sigmaAssoc (fun i v => Fin (F.degree ((G i).graph.label v)))).trans
      ((Equiv.sigmaCongrRight (fun i => (G i).graph.pin)).trans
        ((Equiv.sigmaSumDistrib (fun i => Fin (G i).edges × Bool) B).trans
          (Equiv.sumCongr (Equiv.sigmaProdDistrib (fun i => Fin (G i).edges) Bool).symm
            (Equiv.refl _))))

variable [Fintype I]

def gather : Diagram F (Σ i, B i) := Diagram.ofWiring (pack G)

theorem gather_size :
    (gather G).vertices=∑ i, (G i).vertices ∧ (gather G).edges=∑ i, (G i).edges := by
  simp [gather,Diagram.ofWiring,Fintype.card_sigma]

variable [Fintype D] [DecidableEq D] [DecidableEq I]

theorem gather_eval (x : (Σ i, B i) → D) :
    (gather G).eval x=∏ i, (G i).eval (fun b => x ⟨i,b⟩) := by
  rw [gather,Diagram.eval_ofWiring]
  unfold Diagram.eval Wiring.eval
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (Equiv.piCurry (fun i (_ : Fin (G i).edges) => D))
  intro u
  unfold Wiring.term
  rw [Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table ((G i).graph.label v))
  funext a
  unfold Wiring.port
  let lift : (Fin (G i).edges × Bool ⊕ B i) → (((Σ j, Fin (G j).edges) × Bool) ⊕ Σ i, B i) :=
    fun y => Equiv.sumCongr (Equiv.sigmaProdDistrib (fun j => Fin (G j).edges) Bool).symm
      (Equiv.refl _) (Equiv.sigmaSumDistrib
        (fun j => Fin (G j).edges × Bool) B ⟨i,y⟩)
  rw [show (pack G).pin ⟨⟨i,v⟩,a⟩=lift ((G i).graph.pin ⟨v,a⟩) from rfl]
  rcases (G i).graph.pin ⟨v,a⟩ with ⟨e,c⟩|b <;> rfl

end Holant.Framework.Substitution
