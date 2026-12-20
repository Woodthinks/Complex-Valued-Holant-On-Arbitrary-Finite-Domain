import Holant.ClassicalFiniteMenu
import Holant.ClassicalSectorTupleAverage

/-! Uniform algebraic palette for the bounded spectator normalizers. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open scoped Classical

def inverseRankMenu (bound : ℕ) : FiniteForm.Menu :=
  (FiniteForm.Menu.ranks 1).div (FiniteForm.Menu.ranks bound)

def normalizerMenu (sectors rankBound : ℕ) : FiniteForm.Menu :=
  (inverseRankMenu rankBound).products sectors

theorem inverseRank_mem {bound n : ℕ} (h : n ≤ bound) :
    ((n : ℂ)⁻¹) ∈ (inverseRankMenu bound).values := by
  change ((n : ℂ)⁻¹) ∈ Set.image2 (· / ·)
    ((FiniteForm.Menu.ranks 1).values) ((FiniteForm.Menu.ranks bound).values)
  refine ⟨1,⟨1,by simp,by simp⟩,(n : ℂ),⟨n,h,rfl⟩,?_⟩
  simp

theorem one_mem_inverseRank {bound : ℕ} (h : 1 ≤ bound) :
    (1 : ℂ) ∈ (inverseRankMenu bound).values := by
  simpa using (inverseRank_mem (n := 1) h)

theorem spectatorNormalizer_mem {K : Type} [Fintype K] [DecidableEq K]
    {L : K → Type} [∀ j,Fintype (L j)] (k : K) {sectors rankBound : ℕ}
    (count : Fintype.card K ≤ sectors) (positive : 1 ≤ rankBound)
    (rank : ∀ j,Fintype.card (L j) ≤ rankBound) :
    (∏ j : K,if j = k then (1 : ℂ) else (Fintype.card (L j) : ℂ)⁻¹) ∈
      (normalizerMenu sectors rankBound).values := by
  apply FiniteForm.Menu.prod (A := inverseRankMenu rankBound) _ count
  intro j
  by_cases eq : j = k
  · simp [eq,one_mem_inverseRank positive]
  · simp [eq,inverseRank_mem (rank j)]

end Holant.Pauli.Display.SectorTuple
