import Framework.SystemBinary
import Framework.Glue

/-! Disjoint union and contraction as explicit finite diagrams on an alphabet. The equality wire supplies the cap for contracting two ports of one graph. -/
set_option autoImplicit false
set_option maxHeartbeats 840000
noncomputable section
namespace Holant.Framework.Systems
open Structure Glue Matrix

variable {D A B : Type} [Fintype D] [DecidableEq D] {F : Alphabet D}

theorem empty (F : Alphabet D) : ∃ G : Diagram F Empty, G.eval=1 := by
  let L : Empty → Fin F.count := Empty.elim
  let e : (Σ i, Fin (F.arity (L i))) ≃ Empty := Equiv.equivOfIsEmpty _ _
  exact ⟨inputDiagram F L e,by funext x;simp [inputDiagram_eval]⟩

theorem wire (F : Alphabet D) : ∃ G : Diagram F Bool, G.eval=toTable 1 := by
  obtain ⟨G,p⟩ := one_mem_ordinary F
  exact ⟨G,by rw [← p];exact (table_eq G.eval).symm⟩

theorem disjoint (G : Diagram F A) (H : Diagram F B) :
    ∃ T : Diagram F (A ⊕ B), T.eval=product G.eval H.eval := by
  let e := (Equiv.emptySum Empty A).symm
  let u := (Equiv.emptySum Empty B).symm
  refine ⟨join (rename G e) (rename H u),?_⟩
  funext x
  rw [eval_join,Fintype.sum_unique,eval_rename,eval_rename]
  rfl

theorem cap (G : Diagram F (Bool ⊕ B)) :
    ∃ T : Diagram F B, T.eval=contract G.eval := by
  obtain ⟨H,u⟩ := wire F
  let t := (Equiv.sumEmpty Bool Empty).symm
  refine ⟨rename (join G (rename H t)) (Equiv.sumEmpty B Empty),?_⟩
  funext x
  rw [eval_rename,eval_join,← (Equiv.boolArrowEquivProd D).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  let z := fun a b : D => (Equiv.boolArrowEquivProd D).symm (a,b)
  change (∑ y, G.eval (Sum.elim (z i y) x)*(rename H t).eval _) =
    G.eval (Sum.elim (fun _ => i) x)
  have l (y : D) (v : Empty → D) :
      (rename H t).eval (Sum.elim ((Equiv.boolArrowEquivProd D).symm (i,y)) v)=if i=y then 1 else 0 := by
    rw [eval_rename,u]
    exact Matrix.one_apply
  simp only [l,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  exact congrArg G.eval (congrArg (fun v => Sum.elim v x) (show z i i=(fun _ => i) by
    funext a;cases a <;> rfl))

end Holant.Framework.Systems
