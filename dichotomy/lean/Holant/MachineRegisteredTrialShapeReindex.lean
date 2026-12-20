import Holant.MachineRoutePairRestEquiv
import Holant.MachineRouteFlattenReindex

/-! A change of coordinates preserving the two marked reads and the
spectator coordinates transports the trace test and the rank test together. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

variable {I J K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  {B : J → Type} [∀ j,Fintype (B j)] [∀ j,Nonempty (B j)]
  (i j : I) (different : i ≠ j) (u v : J) (otherDifferent : u ≠ v)
  (first : A i ≃ B u) (second : A j ≃ B v) (word : Config A ≃ Config B)
  (firstRead : ∀ x,word x u = first (x i))
  (secondRead : ∀ x,word x v = second (x j))
  (restRead : ∀ x y,(∀ k,k ≠ i → k ≠ j → x k = y k) →
    ∀ k,k ≠ u → k ≠ v → word x k = word y k)

include firstRead secondRead restRead in
theorem reindex_shape_line [DecidableEq (A i)] [DecidableEq (B u)]
    (align : B u ≃ B v) (g : Config B → K) :
    (Matrix.trace (1 : Matrix (B u) (B u) K) ≠ 1 ∧
      OneLine (Matrix.of (flattenPair u v otherDifferent (f := fun _ : Unit => g) align ()))) ↔
    (Matrix.trace (1 : Matrix (A i) (A i) K) ≠ 1 ∧
      OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => g ∘ word)
        (first.trans (align.trans second.symm)) ()))) := by
  let rest := pairRestEquiv i j different u v otherDifferent first second word firstRead secondRead
  have coords := pairRestEquiv_coordinates i j different u v otherDifferent first second word firstRead secondRead restRead
  let back := first.trans (align.trans second.symm)
  have compatible (x : A i) : second (back x) = align (first x) := by simp [back]
  have line := flattenPair_reindex_oneLine i j different u v otherDifferent
    back align first second rest word compatible coords g
  rw [Matrix.trace_one,Matrix.trace_one,Fintype.card_congr first]
  exact (and_congr Iff.rfl line).symm

end Holant.Oracle.Chart.Weyl
