import Holant.ClassicalSectorTupleAverage
import Holant.MachineScanPlace

/-! Spectator normalizers lift through the existing place whenever their
small positive cardinalities are nonzero in the residue field. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Display.SectorTuple
open Oracle.Chart.Transfer Descent
open scoped Classical

variable {K : Type} [Fintype K] [DecidableEq K]
  {L : K → Type} [∀ k,Fintype (L k)] {F : Type} [Field F]
  (v : Place F) (k : K)

theorem normalizer_scalar
    (unit : ∀ j,j ≠ k → (Fintype.card (L j) : F) ≠ 0) :
    Scalar v (∏ j : K,if k = j then (1 : ℂ) else (Fintype.card (L j) : ℂ)⁻¹)
      (∏ j : K,if k = j then (1 : F) else (Fintype.card (L j) : F)⁻¹) := by
  have each (j : K) : Scalar v
      (if k = j then (1 : ℂ) else (Fintype.card (L j) : ℂ)⁻¹)
      (if k = j then (1 : F) else (Fintype.card (L j) : F)⁻¹) := by
    by_cases same : k = j
    · simpa [same] using Scalar.nat v 1
    · simpa [same] using (Scalar.nat v (Fintype.card (L j))).inv (unit j (Ne.symm same))
  choose a complex residue using each
  refine ⟨∏ j,a j,?_,?_⟩
  · simp only [map_prod,complex]
  · simp only [map_prod,residue]

theorem normalizer_scalar_of_small {p : ℕ} [CharP F p]
    (positive : ∀ j,0 < Fintype.card (L j))
    (small : ∀ j,Fintype.card (L j) < p) :
    Scalar v (∏ j : K,if k = j then (1 : ℂ) else (Fintype.card (L j) : ℂ)⁻¹)
      (∏ j : K,if k = j then (1 : F) else (Fintype.card (L j) : F)⁻¹) :=
  normalizer_scalar v k (fun j _ => card_cast_ne_zero_of_lt j (positive j) (small j))

end Holant.Pauli.Display.SectorTuple
