import Holant.ClassicalRoutePrimalLifts
import Holant.MachineTerminalRetainedSlice

/-! A physical native pair slice and its numerical residue use the
same integral entries, including after independent slot renumbering. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Pauli.Change Oracle.Chart.Weyl
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (ν : Descent.Place K) (i j : I) (different : i ≠ j)
  (f : Config D → ν.A) (z : PairRest (D := D) i j)

omit [∀ i,Fintype (D i)] in
/-- The two slices are reductions of one matrix over the place ring. -/
theorem native_pair_slice :
    Along ν (readPairColumn i j different (ν.A.subtype ∘ f) z)
      (readPairColumn i j different (ν.reduce ∘ f) z) := by
  let A : Matrix (D i) (D j) ν.A := fun a b =>
    f ((pairWord (D := D) i j different).symm ((a,b),z))
  refine ⟨A,?_,?_⟩ <;> ext a b <;> rfl

omit [(i : I) → Fintype (D i)] in
/-- Coordinate changes on both endpoints preserve the shared lift. -/
theorem native_pair_slice_reindexed {A B : Type} (left : A → D i) (right : B → D j) :
    Along ν ((readPairColumn i j different (ν.A.subtype ∘ f) z).submatrix left right)
      ((readPairColumn i j different (ν.reduce ∘ f) z).submatrix left right) :=
  (native_pair_slice ν i j different f z).submatrix left right

/-- If the residue slice has an inverse, the actual complex slice has
an inverse over the same place and its residue is that computed inverse. -/
theorem integral_slice_inverse {A : Type} [Fintype A] [DecidableEq A]
    {M : Matrix A A ℂ} {R N : Matrix A A K}
    (read : Along ν M R) (right : R * N = 1) (left : N * R = 1) :
    M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ Along ν M⁻¹ N := by
  have live : R.det ≠ 0 := by
    have product : R.det * N.det = 1 := by rw [← Matrix.det_mul,right,Matrix.det_one]
    intro zero
    rw [zero,zero_mul] at product
    exact zero_ne_one product
  have sourceLive : M.det ≠ 0 := by
    obtain ⟨A,hA,hR⟩ := read
    have det : Oracle.Chart.Transfer.Scalar ν M.det R.det := by
      refine ⟨A.det,?_,?_⟩
      · rw [← hA]
        exact ν.A.subtype.map_det A
      · rw [← hR]
        exact ν.reduce.map_det A
    exact det.source_ne live
  have unit : IsUnit M.det := isUnit_iff_ne_zero.mpr sourceLive
  have mright : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M unit
  have mleft : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M unit
  obtain ⟨N',dual,_,_⟩ := read.reciprocal_of_det mright live
  exact ⟨mright,mleft,read.reciprocal_matches dual mright left⟩

theorem source_nonzero_of_residue {A B : Type} {M : Matrix A B ℂ} {R : Matrix A B K}
    (read : Along ν M R) (live : R ≠ 0) : M ≠ 0 := by
  obtain ⟨T,hT,hR⟩ := read
  intro zero
  have integral : T = 0 := by
    ext a b
    have entry := congrFun (congrFun hT a) b
    simpa [zero] using entry
  apply live
  rw [← hR,integral]
  ext a b
  simp

/-- Each native per-letter factor and its reciprocal are reductions of
the same unit in the place ring. -/
theorem unit_diagonal {A : Type} [Fintype A] [DecidableEq A] (u : A → ν.Aˣ) :
    Along ν (Matrix.diagonal (fun a => ν.A.subtype (u a).val))
      (Matrix.diagonal (fun a => ν.reduce (u a).val)) := by
  let D : Matrix A A ν.A := Matrix.diagonal (fun a => (u a).val)
  refine ⟨D,?_,?_⟩ <;> ext a b <;> by_cases h : a = b <;>
    simp [D,Matrix.map_apply,h]

theorem unit_diagonal_inverse {A : Type} [Fintype A] [DecidableEq A] (u : A → ν.Aˣ) :
    Along ν (Matrix.diagonal (fun a => ν.A.subtype ((u a)⁻¹ : ν.Aˣ).val))
      (Matrix.diagonal (fun a => ν.reduce ((u a)⁻¹ : ν.Aˣ).val)) :=
  unit_diagonal ν (fun a => (u a)⁻¹)

end Holant.Oracle.Chart.Transfer.Along
