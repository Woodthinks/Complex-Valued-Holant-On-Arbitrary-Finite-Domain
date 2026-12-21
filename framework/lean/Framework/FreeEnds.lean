import Framework.ObservableWire

/-! Opening one edge by a boundary permutation and reinstalling equality wires on all other ends. The two ends remain ordered even at a self-loop. -/
set_option autoImplicit false
set_option maxHeartbeats 1030000
noncomputable section
namespace Holant.Framework.OpenEdge
open Matrix Bond Structure

variable {D V E : Type} [Fintype E] [DecidableEq E]
variable {F : Alphabet D} (G : Wiring F.arity V E Empty)

abbrev Rest (e : E) := {j : E // j≠e}

def places (e : E) : E × Bool ≃ (Rest e × Bool) ⊕ Bool where
  toFun p := if h : p.1=e then Sum.inr p.2 else Sum.inl (⟨p.1,h⟩,p.2)
  invFun := Sum.elim (fun p => (p.1.val,p.2)) (fun b => (e,b))
  left_inv := by
    rintro ⟨j,b⟩
    by_cases h : j=e
    · subst j;simp
    simp [h]
  right_inv := by
    rintro (⟨⟨j,h⟩,b⟩|b)
    · simp [h]
    simp

def words (e : E) : (E × Bool → D) ≃ ((Rest e × Bool → D) × (Bool → D)) :=
  ((places e).arrowCongr (Equiv.refl D)).trans (Equiv.sumArrowEquivProdArrow _ _ D)

omit [Fintype E] in
theorem words_at (e : E) (z : E × Bool → D) :
    (words e z).1=(fun p => z (p.1.val,p.2)) ∧ (words e z).2=(fun b => z (e,b)) :=
  ⟨rfl,rfl⟩

variable [Fintype V]

def box (e : E) :=
  Glue.rename (inputDiagram F G.label (ports G)) (places e)

def free (e : E) (W : Diagram F Bool) : Diagram F Bool :=
  Glue.install (fun _ : Rest e => W) (box G e)

variable [Fintype D] [DecidableEq D]

omit [Fintype E] in
theorem exposed (e : E) (z : E × Bool → D) :
    (box G e).eval (Sum.elim (words e z).1 (words e z).2)=weight G F.entry z := by
  rw [box,Glue.eval_rename,inputDiagram_eval]
  have t : Sum.elim (words e z).1 (words e z).2 ∘ (places e)=z := by
    funext p
    have u (q) : Sum.elim (words e z).1 (words e z).2 q=z ((places e).symm q) := by
      cases q <;> rfl
    rw [Function.comp_apply,u,Equiv.symm_apply_apply]
  rw [t]
  rfl

end Holant.Framework.OpenEdge
