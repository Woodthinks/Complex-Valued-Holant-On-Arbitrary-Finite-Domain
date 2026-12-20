import Holant.ClassicalRouteIntegralSlice

/-! Reindexing and inversion at a common place. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Pauli.Change Oracle.Chart.Weyl
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Nonempty (D i)] (ν : Descent.Place K) (i j : I)
  (different : i ≠ j) (f : Config D → ν.A) (z : PairRest (D := D) i j)
  {A B : Type} [Fintype A] [DecidableEq A]
  (left : D i ≃ A) (right : D j ≃ B) (align : A ≃ B)

def sliceColumn : Matrix A A ℂ :=
  ((readPairColumn i j different (ν.A.subtype ∘ f) z).submatrix left.symm right.symm).submatrix id align

theorem slice_at {pair : Matrix A B K} {pairBack : Matrix A A K}
    (read : pair = (readPairColumn i j different (ν.reduce ∘ f) z).submatrix left.symm right.symm)
    (inv : pair.submatrix id align * pairBack = 1 ∧ pairBack * pair.submatrix id align = 1) :
    let M := sliceColumn ν i j different f z left right align
    Along ν M (pair.submatrix id align) ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧
      Along ν M⁻¹ pairBack := by
  have r : Along ν (sliceColumn ν i j different f z left right align) (pair.submatrix id align) := by
    rw [read]
    exact (native_pair_slice_reindexed ν i j different f z left.symm right.symm).submatrix id align
  exact ⟨r,integral_slice_inverse ν r inv.1 inv.2⟩

end Holant.Oracle.Chart.Transfer.Along
