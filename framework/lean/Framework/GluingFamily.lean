import Framework.Spaces

/-! An ordered family of different ordinary diagrams can be glued into independent blocks. For matching equal-arity slots each copy may use its own graph. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Glue


variable {D B I A : Type} {F : Alphabet D} (G : I → Diagram F B)

def pack : Wiring F.degree (Σ i, Fin (G i).vertices) (Σ i, Fin (G i).edges) (I × B) where
  label v := (G v.1).graph.label v.2
  pin :=
    (Equiv.sigmaAssoc (fun i v => Fin (F.degree ((G i).graph.label v)))).trans
      ((Equiv.sigmaCongrRight (fun i => (G i).graph.pin)).trans
        ((Equiv.sigmaSumDistrib (fun i => Fin (G i).edges × Bool) (fun _ => B)).trans
          (Equiv.sumCongr (Equiv.sigmaProdDistrib (fun i => Fin (G i).edges) Bool).symm
            (Equiv.sigmaEquivProd _ _))))

variable [Fintype I]

def gather : Diagram F (I × B) := Diagram.ofWiring (pack G)

theorem gather_size :
    (gather G).vertices=∑ i, (G i).vertices ∧ (gather G).edges=∑ i, (G i).edges := by
  simp [gather,Diagram.ofWiring,Fintype.card_sigma]

variable [Fintype D] [DecidableEq D] [DecidableEq I]

theorem gather_eval (x : I × B → D) :
    (gather G).eval x=∏ i, (G i).eval (fun b => x (i,b)) := by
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
  let lift : (Fin (G i).edges × Bool ⊕ B) → (((Σ j, Fin (G j).edges) × Bool) ⊕ I × B) :=
    fun y => Equiv.sumCongr (Equiv.sigmaProdDistrib (fun j => Fin (G j).edges) Bool).symm
      (Equiv.sigmaEquivProd _ _) (Equiv.sigmaSumDistrib
        (fun j => Fin (G j).edges × Bool) (fun _ => B) ⟨i,y⟩)
  rw [show (pack G).pin ⟨⟨i,v⟩,a⟩=lift ((G i).graph.pin ⟨v,a⟩) from rfl]
  rcases (G i).graph.pin ⟨v,a⟩ with ⟨e,c⟩|b <;> rfl

variable [Fintype B] [DecidableEq B]

def install (C : Diagram F ((I × B) ⊕ A)) : Diagram F A :=
  rename (join C (rename (gather G) (Equiv.sumEmpty _ Empty).symm)) (Equiv.sumEmpty A Empty)

theorem install_eval (C : Diagram F ((I × B) ⊕ A)) (x : A → D) :
    (install G C).eval x=∑ z : I × B → D,
      C.eval (Sum.elim z x) * ∏ i, (G i).eval (fun b => z (i,b)) := by
  rw [install,eval_rename,eval_join]
  apply Finset.sum_congr rfl
  intro z _
  rw [eval_rename,gather_eval]
  rfl

end Holant.Framework.Glue
