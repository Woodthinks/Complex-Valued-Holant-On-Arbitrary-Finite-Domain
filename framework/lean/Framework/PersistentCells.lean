import Framework.PersistentRows
import Framework.MinorTests

/-! The classification is intrinsic to the completed system. No extra column can arise from taking limits or adjoining a point of a transfer cone. -/
set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace Holant.Framework.Systems
open Interpolation Structure

variable {D : Type} [Fintype D] [DecidableEq D] {F G : Alphabet D}

theorem witness_le (t : completion (actual F)≤completion (actual G))
    {n : ℕ} (w : Witness F n) : Witness G n := by
  obtain ⟨a,b,H,u⟩ := w
  have p : H.eval ∈ (actual F).val (Fin n) := .inr ⟨H,1,(one_smul _ _).symm⟩
  have e : H.eval ∈ hull ((actual G).val (Fin n)) := extension.mp t _ _ p
  obtain ⟨x,m,h⟩ := (Tests.nonpairing b).witness e u
  rcases m with rfl|⟨Y,c,rfl⟩
  · exact (h.1 rfl).elim
  exact ⟨a,b,Y,Tests.reflect_nonpairing h⟩

theorem indecomposable_le (t : completion (actual F)≤completion (actual G))
    {n : ℕ} (w : ∃ H : Diagram F (Fin n), Indecomposable H.eval) :
    ∃ H : Diagram G (Fin n), Indecomposable H.eval := by
  obtain ⟨H,u⟩ := w
  have p : H.eval ∈ (actual F).val (Fin n) := .inr ⟨H,1,(one_smul _ _).symm⟩
  have e : H.eval ∈ hull ((actual G).val (Fin n)) := extension.mp t _ _ p
  obtain ⟨x,m,h⟩ := Tests.indecomposable.witness e u
  rcases m with rfl|⟨Y,c,rfl⟩
  · exact (h.1 rfl).elim
  exact ⟨Y,Tests.reflect_indecomposable h⟩

variable (e : completion (actual F)=completion (actual G))
include e

theorem witnesses (n : ℕ) : Witness F n ↔ Witness G n :=
  ⟨witness_le e.le,witness_le e.ge⟩

theorem has_four : HasQ F ↔ HasQ G := ⟨indecomposable_le e.le,indecomposable_le e.ge⟩

theorem same_first (b : Option ℕ) : First F b ↔ First G b := by
  cases b <;> simp only [First,LeastWitness,witnesses e]

theorem column (c : Column) : InColumn F c ↔ InColumn G c := by
  cases c <;> simp only [InColumn,LeastWitness,witnesses e,has_four e]

theorem invariant [Nonempty D] (r : Row) (c : Column) (b : Option ℕ) :
    ClassifiedAt F (r,c) b ↔ ClassifiedAt G (r,c) b := by
  simp only [ClassifiedAt,InCell,first_row e,column e,same_first e]

omit e in
theorem adjunction [Nonempty D] (u : ∀ i, F.entry i ∈ (actual G).val (Fin (F.arity i)))
    (v : ∀ j, G.entry j ∈ (completion (actual F)).val (Fin (G.arity j)))
    (r : Row) (c : Column) (b : Option ℕ) :
    ClassifiedAt F (r,c) b ↔ ClassifiedAt G (r,c) b := invariant (enlarge u v) r c b

end Holant.Framework.Systems
