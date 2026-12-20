import Holant.MachineRoutePairRestEquiv
import Holant.MachineRouteIntegralPairCut

/-! A selected invertible physical pair column remains an invertible
pair factor after changing all word and letter coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {B : J → Type} [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
  (i j : I) (different : i ≠ j) (u v : J) (otherDifferent : u ≠ v)
  (alignA : A i ≃ A j) (alignB : B u ≃ B v)
  (first : A i ≃ B u) (second : A j ≃ B v)
  (word : Config A ≃ Config B)
  (firstRead : ∀ x,word x u = first (x i))
  (secondRead : ∀ x,word x v = second (x j))
  (restRead : ∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
    ∀ k,k ≠ u → k ≠ v → word x k = word y k)
  (compatible : ∀ x,second (alignA x) = alignB (first x))

include otherDifferent firstRead secondRead restRead compatible in
theorem reindexed_selected_pair_cut (f : Config A → K)
    (line : OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => f) alignA ())))
    (z : PairRest (D := A) i j) (inverse : Matrix (A j) (A i) K)
    (inv : let M := readPairColumn i j different f z; M * inverse = 1 ∧ inverse * M = 1) :
    ∃ (Q : Matrix (B u) (B v) K) (Qback : Matrix (B u) (B u) K) (base : Config B),
      Q = (readPairColumn i j different f z).submatrix first.symm second.symm ∧
      Q.submatrix id alignB * Qback = 1 ∧ Qback * Q.submatrix id alignB = 1 ∧
      Q (base u) (base v) ≠ 0 ∧
      ∀ x y,(∀ k,k ≠ u → k ≠ v → x k = y k) →
        f (word.symm x) * Q (y u) (y v) = f (word.symm y) * Q (x u) (x v) := by
  let rest := pairRestEquiv i j different u v otherDifferent first second word firstRead secondRead
  have coordinates := pairRestEquiv_coordinates i j different u v otherDifferent
    first second word firstRead secondRead restRead
  let g : Config B → K := f ∘ word.symm
  have pull : g ∘ word = f := by funext x; simp [g]
  have line' : OneLine (Matrix.of (flattenPair u v otherDifferent
      (f := fun _ : Unit => g) alignB ())) := by
    apply (flattenPair_reindex_oneLine i j different u v otherDifferent alignA alignB
      first second rest word compatible coordinates g).mp
    simpa [pull] using line
  let Q := readPairColumn u v otherDifferent g (rest z)
  let R := inverse.submatrix second.symm first.symm
  have identify : Q = (readPairColumn i j different f z).submatrix first.symm second.symm := by
    have h := readPairColumn_reindex i j different u v otherDifferent
      first second rest word coordinates g z
    rw [pull] at h
    ext a b
    simpa [Q] using (congrFun (congrFun h (first.symm a)) (second.symm b)).symm
  have both : Q * R = 1 ∧ R * Q = 1 := by
    rw [identify]
    exact pair_inverse_reindex i j u v first second _ inverse inv.1 inv.2
  let Qback := R.submatrix alignB id
  have paired : Q.submatrix id alignB * Qback = 1 ∧ Qback * Q.submatrix id alignB = 1 := by
    constructor
    · unfold Qback
      rw [Matrix.submatrix_mul_equiv,both.1,Matrix.submatrix_id_id]
    · unfold Qback
      rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,both.2,Matrix.submatrix_one_equiv]
  have live : Q ≠ 0 := by
    intro zero
    have h := both.1
    rw [zero,Matrix.zero_mul] at h
    exact zero_ne_one h
  obtain ⟨base,pivot,cut⟩ := oneLine_selected_pair_cut u v otherDifferent alignB g line' (rest z) live
  exact ⟨Q,Qback,base,identify,paired.1,paired.2,pivot,cut⟩

end Holant.Oracle.Chart.Weyl
