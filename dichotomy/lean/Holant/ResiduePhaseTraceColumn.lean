import Holant.ResiduePhaseCoordinateSlice

/-! The construction of a complex representative only needs the
chosen column and its two inverses at the place.  It is independent
of the search that supplied the column. -/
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

theorem complexPair_along {pair : Matrix A B K} {pairBack : Matrix A A K}
    (read : pair = (readPairColumn i j different (ν.reduce ∘ f) z).submatrix left.symm right.symm)
    (inv : pair.submatrix id align * pairBack = 1 ∧ pairBack * pair.submatrix id align = 1) :
    ∃ C : Matrix A A ℂ,Along ν C (pair.submatrix id align) ∧
      C * C⁻¹ = 1 ∧ C⁻¹ * C = 1 ∧ Along ν C⁻¹ pairBack :=
  ⟨sliceColumn ν i j different f z left right align,
    slice_at ν i j different f z left right align read inv⟩

end Holant.Oracle.Chart.Transfer.Along
