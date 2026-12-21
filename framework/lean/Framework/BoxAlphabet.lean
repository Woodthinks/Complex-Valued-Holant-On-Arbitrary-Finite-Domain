import Framework.WordWeights
import Framework.SimulationSize

/-! Enumerate any finite collection of packed labels. Each label is available as an ordinary one-vertex diagram on its original set of positions. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Packing
open Structure

variable {D I : Type} [Fintype I] [DecidableEq D] {m : ℕ} {F : Alphabet D}
variable (A : I → Box F m)

def label (i : Fin (Fintype.card I)) := A ((Fintype.equivFin I).symm i)

def alphabet : Alphabet (Word D m) where
  count := Fintype.card I
  arity i := (label A i).arity
  entry i := (label A i).entry
  algebraic i := (label A i).algebraic

theorem real (h : FixedLift.RealMenu F) : FixedLift.RealMenu (alphabet A) :=
  fun i => (label A i).real h

omit [DecidableEq D] in
theorem onto (i : I) : ∃ j, label A j=A i :=
  ⟨Fintype.equivFin I i,by simp [label]⟩

variable [Fintype D]

theorem gate (i : I) :
    ∃ G : Diagram (alphabet A) (A i).positions, G.eval=(A i).value := by
  obtain ⟨j,t⟩ := onto A i
  rw [← t]
  let e := (label A j).enum.symm
  refine ⟨singleDiagram (alphabet A) j e,?_⟩
  funext x
  erw [singleDiagram_eval]
  change (label A j).value ((x ∘ e) ∘ (label A j).enum)=_
  rw [Function.comp_assoc,Equiv.symm_comp_self]
  rfl

omit [Fintype D] in
theorem bounded {r : ℕ} (k : 2≤r) (h : ∀ i, (A i).arity ≤ r) :
    FixedLift.small (alphabet A) r := ⟨k,fun _ => h _⟩

end Holant.Framework.Packing
