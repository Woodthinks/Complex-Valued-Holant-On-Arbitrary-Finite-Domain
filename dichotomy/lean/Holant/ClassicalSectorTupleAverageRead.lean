import Holant.ClassicalSectorTupleAverage
import Holant.MachineSectorTupleRead
import Holant.ClassicalBlocksValue

/-! The product formula used by the machine equals the normalized
physical tuple sum. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open scoped Classical

variable {K : Type} [Fintype K] [DecidableEq K]
  {L : K → Type} [∀ k,Fintype (L k)] {F : Type} [Field F]

theorem averageValue_selected_mul (k : K) (weight : L k → F) (row : ∀ j,L j) :
    averageValue k weight row = weight (row k) *
      ∏ j : K,if k = j then (1 : F) else (Fintype.card (L j) : F)⁻¹ := by
  let active (j : K) : F := if j = k then weight (row k) else 1
  let spectator (j : K) : F := if k = j then 1 else (Fintype.card (L j) : F)⁻¹
  have each (j : K) : averageFactor k weight j (row j) = active j * spectator j := by
    by_cases eq : j = k
    · subst j
      simp [averageFactor,active,spectator]
    · simp [averageFactor,active,spectator,eq,Ne.symm eq]
  have activeProduct : (∏ j,active j) = weight (row k) := by
    rw [Finset.prod_eq_single k]
    · simp [active]
    · intro j _ ne
      simp [active,ne]
    · intro absent
      exact (absent (Finset.mem_univ k)).elim
  simp only [averageValue,each,Finset.prod_mul_distrib,activeProduct,spectator]

/-- Replacing the canonical padded line by its free-tuple average
preserves its complete sum, including cancellation in the field. -/
theorem averageValue_sum_eq_padded (default : ∀ j,L j) (k : K)
    (weight : L k → F)
    (unit : ∀ j,j ≠ k → (Fintype.card (L j) : F) ≠ 0) :
    (∑ row,averageValue k weight row) = ∑ row,value default k weight row := by
  rw [sum_averageValue k weight unit,sum_value default k weight]

theorem averageValue_detects_block [DecidableEq F] {d b : ℕ}
    (block : Option (ClassicalSum.Block (∀ j,L j) F d b))
    (default : ∀ j,L j) (k : K) (weight : L k → F)
    (unit : ∀ j,j ≠ k → (Fintype.card (L j) : F) ≠ 0)
    (padded : ∀ row,ClassicalSum.Block.lines block row = value default k weight row) :
    (∑ row,averageValue k weight row) ≠ 0 ↔
      (∑ row,ClassicalSum.Block.lines block row) ≠ 0 := by
  rw [averageValue_sum_eq_padded default k weight unit]
  simp only [padded]

end Holant.Pauli.Display.SectorTuple
