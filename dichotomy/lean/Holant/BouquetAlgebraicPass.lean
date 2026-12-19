import Holant.BouquetOrdinaryReverse
import Holant.ManyWireAlgebraic

/-! The rank test of the two original wires is the ordinary test of a
balanced bouquet. Entrywise field automorphisms preserve the rank test in
any frame. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Bouquet
open Cook.Directed Matrix Channel

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

/-- The rank test in the current paired frame. It does not use complex
conjugation in forming the diagram cones or their rank strata. -/
def AlgebraicPass (T : Four D) : Prop :=
  ∀ i : Bool × Bool, NoFourPortRankLoss (Many.singleWireOutputs (Cook.Directed.start T) i)

theorem ordinary_iff_algebraicPass {T : Four D} (hb : Directed.Balanced T) :
    Directed.Ordinary T ↔ AlgebraicPass T :=
  (ordinary_iff_physical hb).trans
    (Many.physical_iff_algebraic_wireRanks (Cook.Directed.start_one T) (fun _ => ⟨()⟩)
      (Cook.Directed.balanced_start hb))

theorem passesBase_iff_algebraicPass_at {T U : Four D} (hb : Directed.Balanced U)
    (hv : ∀ c : Cover, c.value U = c.value T) :
    Directed.PassesBase T ↔ U = 0 ∨ AlgebraicPass U := by
  rw [← Invariant.passes_of_values hv, Directed.passes_iff_at (Gauge.mem_closure U) hb,
    ordinary_iff_algebraicPass hb]

omit [Fintype D] [Nonempty D] in
theorem start_map (σ : ℂ ≃+* ℂ) (T : Four D) :
    Cook.Directed.start (σ ∘ T) = Many.mapGates σ (Cook.Directed.start T) := by
  have h (b : Bool) : Cook.Directed.padded (σ ∘ T) b = (Cook.Directed.padded T b).map σ := by
    cases b
    · change (1 : Gate base D) = (1 : Gate base D).map σ
      exact (Matrix.map_one σ (map_zero σ) (map_one σ)).symm
    · rfl
  ext M
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨Cook.Directed.padded T b,⟨b,rfl⟩,(h b).symm⟩
  · rintro ⟨_,⟨b,rfl⟩,rfl⟩
    exact ⟨b,h b⟩

omit [Nonempty D] in
theorem algebraicPass_map (σ : ℂ ≃+* ℂ) (T : Four D) :
    AlgebraicPass (σ ∘ T) ↔ AlgebraicPass T := by
  unfold AlgebraicPass
  rw [start_map]
  exact Many.noWireRankLoss_map σ _

end Holant.Bouquet
