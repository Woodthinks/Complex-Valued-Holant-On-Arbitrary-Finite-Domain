import Framework.WordBox

/-! The table expanded in the enumerated positions, and exact preservation of algebraic and real entries. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing.Box


open scoped ComplexConjugate
variable {D : Type} {m : ℕ} {F : Alphabet D} (T : Box F m)

theorem arrange (x : Letters T.span → D) :
    (write T.span x) ∘ T.enum=write T.lengths (x ∘ T.indices.symm) := by
  funext i
  obtain ⟨j,rfl⟩ := T.enum.symm.surjective i
  rw [Function.comp_apply,Equiv.apply_symm_apply]
  apply congrArg (Sigma.mk (T.span j))
  funext k
  have s : (⟨T.enum.symm j,k⟩ : Letters T.lengths)=T.indices ⟨j,k⟩ := rfl
  change x ⟨j,k⟩=x (T.indices.symm ⟨T.enum.symm j,k⟩)
  rw [s,Equiv.symm_apply_apply]

variable [DecidableEq D]

theorem unpack (x : Letters T.span → D) :
    T.entry (write T.span x)=∏ v, F.table (T.nodes v) (fun i => x (T.pins ⟨v,i⟩)) := by
  rw [entry,T.arrange,T.read]
  rfl

theorem algebraic (x : Fin T.arity → Word D m) : IsAlgebraic ℚ (T.entry x) := by
  by_cases k : T.entry x=0
  · rw [k]; exact isAlgebraic_zero
  obtain ⟨z,h⟩ := T.supported k
  rw [entry,← h,T.read,raw]
  have a (v) := OddLift.raw_algebraic F (some (T.nodes v)) (fun i => z (T.wiring ⟨v,i⟩))
  generalize (Finset.univ : Finset (Fin T.vertices)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isAlgebraic_one
  | @insert i s t u => rw [Finset.prod_insert t]; exact (a i).mul u

theorem real (a : FixedLift.RealMenu F) (x : Fin T.arity → Word D m) :
    conj (T.entry x)=T.entry x := by
  by_cases k : T.entry x=0
  · rw [k,map_zero]
  obtain ⟨z,h⟩ := T.supported k
  rw [entry,← h,T.read,raw,map_prod]
  exact Finset.prod_congr rfl fun i _ => OddLift.raw_real F a (some (T.nodes i)) _

end Holant.Framework.Packing.Box
