import Framework.ObservableWire
import Framework.LabelInclusion

/-! A bridge from one wire to a bundle can be attached to all ports of an arbitrary input label. The ordinary graph realizes the rectangular basis change before compression. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.BundledEdges
open Matrix Bond Structure

variable {B D : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}
variable (J : Diagram F (Unit ⊕ B))

def bridge : Matrix D (B → D) ℂ :=
  Matrix.of fun d x => J.eval (Sum.elim (fun _ => d) x)

def layout (A B : Type) : A × (Unit ⊕ B) ≃ A ⊕ (A × B) :=
  (Equiv.prodSumDistrib A Unit B).trans
    (Equiv.sumCongr (Equiv.prodUnique _ _) (Equiv.refl _))

def attach (i : Fin F.count) : Diagram F (Fin (F.arity i) × B) :=
  let A := Fin (F.arity i)
  Glue.rename (Glue.join (singleDiagram F i (Equiv.sumEmpty A Empty).symm)
    (Glue.rename (Glue.gather fun _ : A => J) (layout A B))) (Equiv.emptySum Empty _)

theorem attach_change : labels (attach J)=change F.entry (bridge J) := by
  funext i x
  rw [labels,attach,Glue.eval_rename,Glue.eval_join]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [singleDiagram_eval,Glue.eval_rename,Glue.gather_eval]
  apply congrArg (F.entry i w * ·)
  refine Finset.prod_congr rfl fun a _ => ?_
  apply congrArg J.eval
  funext z
  cases z <;> rfl

variable {I L R : Type} [Fintype L] {r : I → ℕ}

omit [DecidableEq D] in
theorem twice (f : (i : I) → Tensor D (r i)) (X : Matrix D L ℂ) (Y : Matrix L R ℂ) :
    change (change f X) Y=change f (X*Y) := by
  funext i x
  unfold change
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Matrix.mul_apply,Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_assoc,Finset.prod_mul_distrib]

end Holant.Framework.BundledEdges
