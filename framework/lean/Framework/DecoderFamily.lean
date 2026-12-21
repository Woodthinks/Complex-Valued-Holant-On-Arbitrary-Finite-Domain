import Framework.DecoderStep
import Framework.VariableFamily

/-! Attach one independent decoder to each word of a packed diagram. The resulting product of tests is a single equality on the full ordered list of letters. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Glue

variable {D P : Type} {m : ℕ} [Fintype P] [DecidableEq P] [Fintype D] [DecidableEq D]
variable {K : Alphabet (Word D m)} (a : 0<m) (b : P → Fin m)
variable (T : Diagram K P) (G : (i : P) → Diagram K (Unit ⊕ Place (b i)))

def groups : (Σ i, Unit ⊕ Place (b i)) ≃ P ⊕ Letters b :=
  (Equiv.sigmaSumDistrib (fun _ => Unit) (fun i => Place (b i))).trans
    (Equiv.sumCongr ((Equiv.sigmaEquivProd P Unit).trans (Equiv.prodPUnit P)) (Equiv.refl _))

def attach : Diagram K (Letters b) :=
  rename (join (rename T (Equiv.sumEmpty P Empty).symm)
    (rename (Substitution.gather G) (groups b))) (Equiv.emptySum Empty _)

theorem attachment (y : Letters b → Word D m) :
    (attach b T G).eval y=∑ z, T.eval z *
      ∏ i, (G i).eval (Sum.elim (fun _ => z i) (fun u => y ⟨i,u⟩)) := by
  rw [attach,eval_rename,eval_join]
  apply Finset.sum_congr rfl
  intro z _
  rw [eval_rename,eval_rename,Substitution.gather_eval]
  apply congrArg (T.eval z * ·)
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (G i).eval
  funext j
  cases j <;> rfl

omit [DecidableEq P] [Fintype D] in
theorem full_test (x : Letters b → D) (y : Letters b → Word D m) :
    (∏ i, if (fun k => y ⟨i,k⟩) = single D a ∘ (fun k => x ⟨i,k⟩) then (1:ℂ) else 0) =
      if y=single D a ∘ x then 1 else 0 := by
  rw [Fintype.prod_boole]
  have t : (∀ i, (fun k => y ⟨i,k⟩) = single D a ∘ (fun k => x ⟨i,k⟩)) ↔ y=single D a ∘ x := by
    constructor
    · intro h
      funext i
      exact congrFun (h i.1) i.2
    rintro rfl i
    rfl
  exact if_congr t rfl rfl

end Holant.Framework.Packing
