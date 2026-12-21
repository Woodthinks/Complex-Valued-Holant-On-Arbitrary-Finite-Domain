import Framework.ReplaceLabels
import Framework.Spaces

/-! A finite menu with arbitrary label names. Its ordinary entries can be used at their original arities across all types of boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 750000
noncomputable section
namespace Holant.Framework.Slots
open Structure BinaryFactors

variable {D I : Type} [Fintype I]

structure Menu (D I : Type) where
  size : I → ℕ
  value : (i : I) → (Fin (size i) → D) → ℂ
  ok : ∀ i x, IsAlgebraic ℚ (value i x)

namespace Menu
variable (U : Menu D I)
def alphabet : Alphabet D where
  count := Fintype.card I
  arity := U.size ∘ (Fintype.equivFin I).symm
  entry j := U.value ((Fintype.equivFin I).symm j)
  algebraic _ := U.ok _

variable [DecidableEq D]

theorem available (i : I) : Available U.alphabet (U.value i) := by
  obtain ⟨j,rfl⟩ := (Fintype.equivFin I).symm.surjective i
  exact present U.alphabet (some j)

omit [DecidableEq D] in
theorem factors (h : ∀ i, Factored (U.value i)) :
    ∀ j, Factored (U.alphabet.entry j) := fun _ => h _

variable [Fintype D]

theorem realize (i : I) : ∃ T : Diagram U.alphabet (Fin (U.size i)), T.eval=U.value i := by
  obtain ⟨j,rfl⟩ := (Fintype.equivFin I).symm.surjective i
  exact ⟨singleDiagram U.alphabet j (Equiv.refl _),
    funext fun _ => singleDiagram_eval _ _ _ _⟩

theorem included (i : I) : U.value i ∈ Spaces.on U.alphabet (Fin (U.size i)) := by
  obtain ⟨G,e⟩ := U.realize i
  rw [← e]
  exact Spaces.diagram _

end Menu

theorem factor_product {A : Type} [Fintype A] (u : A → D → ℂ) :
    Factored (fun x : A → D => ∏ j, u j (x j)) := by
  have l := factored_product (fun j (x : PUnit.{1} → D) => u j (x PUnit.unit))
    (fun _ => short_factor _ (by simp))
  exact l.rename (Equiv.sigmaPUnit A)

end Holant.Framework.Slots
