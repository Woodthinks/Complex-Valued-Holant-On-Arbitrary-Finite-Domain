import Holant.BinaryNetwork
import Holant.BinaryContract
import Holant.BinaryMarginal

/-! Every directed diagram on a pairing product evaluates to another
product of factors with at most two arguments. Renumbering allows the
contraction of an arbitrary edge, including a loop, at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.BinaryFactors
open scoped Classical

variable {D B : Type} [Fintype D] [Nonempty D] [Fintype B]

private def splitEdge (n : ℕ) (B : Type) :
    ((Fin (n+1) × Bool) ⊕ B) ≃ (Bool ⊕ ((Fin n × Bool) ⊕ B)) where
  toFun
    | .inl (i,b) => Fin.cases (.inl b) (fun j => .inr (.inl (j,b))) i
    | .inr x => .inr (.inr x)
  invFun
    | .inl b => .inl (0,b)
    | .inr (.inl (j,b)) => .inl (j.succ,b)
    | .inr (.inr x) => .inr x
  left_inv := by
    rintro (⟨i,b⟩ | x)
    · cases i using Fin.cases <;> rfl
    · rfl
  right_inv := by
    rintro (b | ⟨i,b⟩ | x) <;> rfl

theorem factored_trace {n : ℕ} {f : (((Fin n × Bool) ⊕ B) → D) → ℂ}
    (h : Factored f) :
    Factored (fun x : B → D => ∑ u : Fin n → D, f (Sum.elim (fun p => u p.1) x)) := by
  induction n with
  | zero =>
    have z := h.rename (Equiv.emptySum (Fin 0 × Bool) B)
    convert z using 1
    funext x
    rw [Fintype.sum_unique]
    apply congrArg f
    funext p
    rcases p with ⟨i,_⟩ | b
    · exact Fin.elim0 i
    · rfl
  | succ n ih =>
    have t := ih (contract (h.rename (splitEdge n B)))
    convert t using 1
    funext x
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => D)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun d _ => congrArg f ?_
    funext p
    rcases p with ⟨i,b⟩ | j
    · cases i using Fin.cases <;> simp [Fin.consEquiv,splitEdge]
    · rfl

variable [DecidableEq D] {a b c : ℕ} {T : Four D}

theorem factored_eval (g : Directed.Test a b c) (hp : Structure.Pairing (ordered T)) :
    Factored (g.graph.eval (Directed.weight T)) := by
  have h := factored_product (fun v => Directed.weight T (g.graph.label v))
    (fun v => factored_weight T hp _)
  exact factored_trace (h.rename g.graph.pin)

theorem ordinary (hp : Structure.Pairing (ordered T)) : Directed.Ordinary T := by
  intro a b c g X Y Z i j k u v w
  exact pass (factored_eval g hp) u v w

end Holant.BinaryFactors
