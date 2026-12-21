import Framework.LabelInclusion
import Framework.FixedShape

/-! Delete identically zero inputs. Detecting one such vertex settles the whole product. In both other directions the graph size and exact value stay unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Nonzero


open scoped Classical
variable {D : Type} (F : Alphabet D)

abbrev Kept := {i // F.entry i≠0}
def nth (i : Fin (Fintype.card (Kept F))) := (Fintype.equivFin (Kept F)).symm i

def trim : Alphabet D where
  count := Fintype.card (Kept F)
  arity i := F.arity (nth F i)
  entry i := F.entry (nth F i)
  algebraic i := F.algebraic (nth F i)

theorem valid (i : Fin (trim F).count) : (trim F).entry i≠0 := (nth F i).property

theorem bounded {r : ℕ} (k : FixedLift.small F r) : FixedLift.small (trim F) r :=
  ⟨k.1,fun _ => k.2 _⟩

theorem real (k : FixedLift.RealMenu F) : FixedLift.RealMenu (trim F) := fun _ => k _

def lift : (trim F).Label → F.Label := Option.map (fun i => (nth F i).val)

theorem degree (j) : (trim F).degree j=F.degree (lift F j) := by cases j <;> rfl

variable [DecidableEq D]

theorem same (j) (x) : (trim F).table j x=F.table (lift F j) (x ∘ (finCongr (degree F j)).symm) :=
  by cases j <;> rfl

theorem excluded (i : F.Label) (h : i ∉ Set.range (lift F)) : F.table i=0 := by
  cases i with
  | none => exact (h ⟨none,rfl⟩).elim
  | some i =>
    change F.entry i=0
    by_contra k
    let z : Kept F := ⟨i,k⟩
    apply h
    refine ⟨some (Fintype.equivFin (Kept F) z),?_⟩
    change some ((Fintype.equivFin (Kept F)).symm (Fintype.equivFin (Kept F) z)).val=some i
    rw [Equiv.symm_apply_apply]

variable [Fintype D]

theorem forward (G : Instance F) :
    Holant.partition G=0 ∨ ∃ H : Instance (trim F), H.size=G.size ∧ Holant.partition H=Holant.partition G := by
  by_cases t : ∀ v, G.graph.label v ∈ Set.range (lift F)
  · obtain ⟨W,w⟩ := Plans.restrict _ _ _ (degree F) (same F) G.graph t
    exact Or.inr ⟨⟨_,_,W⟩,rfl,w.symm⟩
  obtain ⟨v,k⟩ := not_forall.mp t
  left
  apply Finset.sum_eq_zero
  intro z _
  exact Finset.prod_eq_zero (Finset.mem_univ v) (congrFun (excluded F _ k) _)

theorem backward (H : Instance (trim F)) :
    ∃ G : Instance F, H.size=G.size ∧ Holant.partition H=Holant.partition G := by
  obtain ⟨W,w⟩ := Plans.raise _ _ _ (degree F) (same F) H.graph
  exact ⟨⟨_,_,W⟩,rfl,w⟩

end Holant.Framework.Nonzero
