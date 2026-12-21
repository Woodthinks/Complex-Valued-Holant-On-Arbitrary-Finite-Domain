import Holant.Network
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! Gluing two ordered diagrams along specified pins and keeping the
other two ordered lists. No graph simplicity condition is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Framework.Glue
variable {A B C D E : Type} {F : Alphabet D}

def rename (G : Diagram F A) (e : A ≃ B) : Diagram F B where
  vertices := G.vertices
  edges := G.edges
  graph := {
    label := G.graph.label
    pin := G.graph.pin.trans (Equiv.sumCongr (Equiv.refl _) e) }

private def pins (M N A B C : Type) :
    ((M × Bool) ⊕ A ⊕ B) ⊕ ((N × Bool) ⊕ A ⊕ C) ≃
      ((A ⊕ M ⊕ N) × Bool) ⊕ B ⊕ C where
  toFun
    | .inl (.inl (m,z)) => .inl (.inr (.inl m),z)
    | .inr (.inl (n,z)) => .inl (.inr (.inr n),z)
    | .inl (.inr (.inl a)) => .inl (.inl a,false)
    | .inr (.inr (.inl a)) => .inl (.inl a,true)
    | .inl (.inr (.inr b)) => .inr (.inl b)
    | .inr (.inr (.inr c)) => .inr (.inr c)
  invFun
    | .inl (.inr (.inl m),z) => .inl (.inl (m,z))
    | .inl (.inr (.inr n),z) => .inr (.inl (n,z))
    | .inl (.inl a,false) => .inl (.inr (.inl a))
    | .inl (.inl a,true) => .inr (.inr (.inl a))
    | .inr (.inl b) => .inl (.inr (.inr b))
    | .inr (.inr c) => .inr (.inr (.inr c))
  left_inv := by rintro ((⟨m,z⟩ | (a|b)) | (⟨n,z⟩ | (a|c))) <;> rfl
  right_inv := by rintro (⟨(a|(m|n)),(_|_)⟩ | (b|c)) <;> rfl

def joined (G : Diagram F (A ⊕ B)) (H : Diagram F (A ⊕ C)) :
    Wiring F.degree (Fin G.vertices ⊕ Fin H.vertices) (A ⊕ Fin G.edges ⊕ Fin H.edges)
        (B ⊕ C) where
  label := Sum.elim G.graph.label H.graph.label
  pin := (Equiv.sumSigmaDistrib (fun v => Fin (F.degree
    (Sum.elim G.graph.label H.graph.label v)))).trans
      ((Equiv.sumCongr G.graph.pin H.graph.pin).trans (pins _ _ _ _ _))

def join [Fintype A] (G : Diagram F (A ⊕ B)) (H : Diagram F (A ⊕ C)) : Diagram F (B ⊕ C) :=
  Diagram.ofWiring (joined G H)

theorem vertices [Fintype A] (G : Diagram F (A ⊕ B)) (H : Diagram F (A ⊕ C)) :
    (join G H).vertices = G.vertices + H.vertices := by
  simp [join,Diagram.ofWiring,Fintype.card_sum]

variable [Fintype D] [DecidableEq D]

theorem eval_rename (G : Diagram F A) (e : A ≃ B) (x : B → D) :
    (rename G e).eval x = G.eval (x ∘ e) := by
  unfold Diagram.eval Wiring.eval Wiring.term
  refine Finset.sum_congr rfl fun u _ => Finset.prod_congr rfl fun v _ => ?_
  apply congrArg (F.table (G.graph.label v))
  funext i
  dsimp only [rename,Wiring.port,Equiv.trans_apply,Equiv.sumCongr_apply]
  cases G.graph.pin ⟨v,i⟩ <;> rfl

private def states (D E H ι : Type) :
    (ι → D) × (E → D) × (H → D) ≃ ((ι ⊕ E ⊕ H) → D) :=
  ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow E H D).symm).trans
    (Equiv.sumArrowEquivProdArrow ι (E ⊕ H) D).symm

theorem eval_join [Fintype A] [DecidableEq A] (G : Diagram F (A ⊕ B))
    (H : Diagram F (A ⊕ C)) (x : B ⊕ C → D) :
    (join G H).eval x = ∑ z : A → D,
      G.eval (Sum.elim z (x ∘ Sum.inl)) * H.eval (Sum.elim z (x ∘ Sum.inr)) := by
  rw [join,Diagram.eval_ofWiring,Wiring.eval,
    ← (states D (Fin G.edges) (Fin H.edges) A).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold Diagram.eval Wiring.eval
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold Wiring.term
  rw [Fintype.prod_sum_type]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun w _ => ?_
    apply congrArg (F.table (G.graph.label w))
    funext a
    unfold Wiring.port
    rw [show (joined G H).pin ⟨.inl w,a⟩ =
      pins _ _ _ _ _ (.inl (G.graph.pin ⟨w,a⟩)) from rfl]
    rcases G.graph.pin ⟨w,a⟩ with ⟨e,c⟩ | (i|i) <;> rfl
  · refine Finset.prod_congr rfl fun w _ => ?_
    apply congrArg (F.table (H.graph.label w))
    funext a
    unfold Wiring.port
    rw [show (joined G H).pin ⟨.inr w,a⟩ =
      pins _ _ _ _ _ (.inr (H.graph.pin ⟨w,a⟩)) from rfl]
    rcases H.graph.pin ⟨w,a⟩ with ⟨e,c⟩ | (i|i) <;> rfl

end Holant.Framework.Glue
