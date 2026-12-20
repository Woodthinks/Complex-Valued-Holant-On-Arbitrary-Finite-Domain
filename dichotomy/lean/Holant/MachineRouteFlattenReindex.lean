import Holant.MachineRouteLineField
import Holant.MachineTerminalNativeProbe

/-! The physical and finite-branch flattenings have the same OneLine
property when their pair axes and spectator word are reindexed together. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Transfer.OneLine
open Matrix
open scoped Classical

variable {A B C D K : Type} [Field K]
  (row : A ≃ B) (col : C ≃ D) (F : Matrix (B × B) D K)

theorem reindex_iff : OneLine (F.submatrix (row.prodCongr row) col) ↔ OneLine F := by
  constructor
  · rintro ⟨live,minors⟩
    refine ⟨?_,?_⟩
    · intro zero
      apply live
      rw [zero]
      rfl
    · intro i j a b
      have h := minors ((row.prodCongr row).symm i) ((row.prodCongr row).symm j)
        (col.symm a) (col.symm b)
      simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using h
  · rintro ⟨live,minors⟩
    refine ⟨?_,?_⟩
    · intro zero
      apply live
      ext i j
      have h := congrFun (congrFun zero ((row.prodCongr row).symm i)) (col.symm j)
      simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply,Matrix.zero_apply] using h
    · intro i j a b
      exact minors ((row.prodCongr row) i) ((row.prodCongr row) j) (col a) (col b)

end Holant.Oracle.Transfer.OneLine

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {B : J → Type} [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
  (i j : I) (different : i ≠ j) (u v : J) (otherDifferent : u ≠ v)
  (alignA : A i ≃ A j) (alignB : B u ≃ B v)
  (first : A i ≃ B u) (second : A j ≃ B v)
  (rest : PairRest (D := A) i j ≃ PairRest (D := B) u v)
  (word : Config A ≃ Config B)
  (compatible : ∀ x,second (alignA x) = alignB (first x))
  (coordinates : ∀ x y z,word ((pairWord (D := A) i j different).symm ((x,y),z)) =
    (pairWord (D := B) u v otherDifferent).symm ((first x,second y),rest z))

include compatible coordinates in
omit [Field K] [∀ i,Fintype (A i)] [∀ j,Fintype (B j)] in
theorem flattenPair_reindex (f : Config B → K) :
    Matrix.of (flattenPair i j different (f := fun _ : Unit => f ∘ word) alignA ()) =
      (Matrix.of (flattenPair u v otherDifferent (f := fun _ : Unit => f) alignB ())).submatrix
        (first.prodCongr first) rest := by
  ext a z
  simp only [Matrix.of_apply,Matrix.submatrix_apply,flattenPair,Function.comp_apply]
  rw [coordinates,compatible]
  rfl

include compatible coordinates in
omit [∀ i,Fintype (A i)] [∀ j,Fintype (B j)] in
theorem flattenPair_reindex_oneLine (f : Config B → K) :
    OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => f ∘ word) alignA ())) ↔
      OneLine (Matrix.of (flattenPair u v otherDifferent (f := fun _ : Unit => f) alignB ())) := by
  rw [flattenPair_reindex i j different u v otherDifferent alignA alignB first second rest word compatible coordinates]
  exact OneLine.reindex_iff first rest _

include coordinates in
omit [Field K] [∀ i,Fintype (A i)] [∀ j,Fintype (B j)] in
theorem readPairColumn_reindex (f : Config B → K) (z : PairRest (D := A) i j) :
    readPairColumn i j different (f ∘ word) z =
      (readPairColumn u v otherDifferent f (rest z)).submatrix first second := by
  ext a b
  simp only [readPairColumn,Matrix.submatrix_apply,Function.comp_apply]
  rw [coordinates]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [∀ i,Nonempty (A i)] [∀ j,Nonempty (B j)] in
/-- The two-sided inverse follows the separate endpoint letter
equivalences used by the actual physical row. -/
theorem pair_inverse_reindex
    (M : Matrix (A i) (A j) K) (N : Matrix (A j) (A i) K)
    (left : M * N = 1) (right : N * M = 1) :
    let X := M.submatrix first.symm second.symm
    let Y := N.submatrix second.symm first.symm
    X * Y = 1 ∧ Y * X = 1 := by
  constructor
  · rw [Matrix.submatrix_mul_equiv,left,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,right,Matrix.submatrix_one_equiv]
end Holant.Oracle.Chart.Weyl
