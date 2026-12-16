import Holant.ShapeStar
import Holant.ShapeSite
import Holant.CookBase
import Holant.CookRank
import Holant.CookUniform

/-! A single number field and a single oracle for all ordinary diagrams
of a fixed balanced representative, for every choice of ordered slots. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cook.Directed
open Holant.Rank Holant.Interpolation Gauge Matrix
variable {D : Type} [Fintype D] [DecidableEq D] {T : Four D}
variable {F : Alphabet D}

theorem start_common (h : ∀ i, IsAlgebraic ℚ (T i)) : Common (start T) := by
  have h₀ : Common (∅ : Set (Gate base D)) :=
    ⟨⊥,inferInstance,by simp⟩
  have h₁ : Alg (physical T) := fun x y => h _
  have h₂ : Alg (1 : Gate base D) := by
    intro i j
    rw [Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  apply ((h₀.insert h₁).insert h₂).mono
  rintro _ ⟨_|_,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

theorem plus_one_common {C : Type} [Fintype C] [DecidableEq C]
    {A : Bundle C} {S : Set (Gate A D)} (B : Bundle C) (h : Common S) :
    Common (insert 1 (realized B S)) := by
  have u := Shape.common h B
  obtain ⟨K,hK,h⟩ := u
  refine ⟨K,hK,?_⟩
  rintro M (rfl|hm)
  · exact within_one _
  · exact h M hm

variable [Nonempty D]

theorem source_ordinary (g : Gadget F) (hu : T ∈ closure (Gauge.orbit g.eval))
    (ha : ∀ i, IsAlgebraic ℚ (T i)) (B : Bundle Bool) :
    Source (FiniteSupply true (Promised g)) (Submonoid.closure (insert 1 (realized B (start T)))) :=
  ((supply_on_cover g hu).finite.insert_one (B := B) (start_one T) (fun _ => ⟨()⟩)).to_source
    (Set.mem_insert _ _) (plus_one_common B (start_common ha))

theorem start_id (B : Bundle Bool) (T : Four D) : OpenCone (start T) B 1 := by
  obtain ⟨a,ha,h⟩ := realized_one B (start_one T) (fun _ => ⟨()⟩)
  exact OpenCone.of_scaled h ha

omit [Nonempty D] in
theorem start_closed {B : Bundle Bool} (h : Holant.Directed.Balanced T)
    {M : Gate B D} (hm : OpenCone (start T) B M) : OpenCone (start T) B Mᴴ :=
  hm.adjoint (balanced_start h)

end Holant.Cook.Directed
