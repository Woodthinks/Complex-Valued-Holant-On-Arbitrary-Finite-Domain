import Holant.MachineRouteReindexedPairCut

/-! A physical slice and a numbered slice may use distinct instances of
decidable equality for their identity matrices. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

private theorem pair_one {A k : Type} [Field k] [d : DecidableEq A] {M : Matrix A A k}
    (h : M = 1) (e : DecidableEq A) : letI := e; M = 1 := by
  have he : e = d := Subsingleton.elim _ _
  subst e
  exact h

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
theorem reindexed_numbered_pair_cut [di : DecidableEq (A i)] [dj : DecidableEq (A j)]
    [du : DecidableEq (B u)] (f : Config A → K)
    (line : OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => f) alignA ())))
    (z : PairRest (D := A) i j) (inverse : Matrix (A j) (A i) K)
    (inv : let M := readPairColumn i j different f z; M * inverse = 1 ∧ inverse * M = 1) :
    ∃ (Q : Matrix (B u) (B v) K) (Qback : Matrix (B u) (B u) K) (base : Config B),
      Q = (readPairColumn i j different f z).submatrix first.symm second.symm ∧
      Q.submatrix id alignB * Qback = 1 ∧ Qback * Q.submatrix id alignB = 1 ∧
      Q (base u) (base v) ≠ 0 ∧
      ∀ x y,(∀ k,k ≠ u → k ≠ v → x k = y k) →
        f (word.symm x) * Q (y u) (y v) = f (word.symm y) * Q (x u) (x v) := by
  have aux := reindexed_selected_pair_cut i j different u v otherDifferent
    alignA alignB first second word firstRead secondRead restRead compatible
    f line z inverse ⟨pair_one (d := di) inv.1 (fun a b => Classical.propDecidable (a = b)),
      pair_one (d := dj) inv.2 (fun a b => Classical.propDecidable (a = b))⟩
  obtain ⟨Q,Qback,base,ident,l,r,pivot,cut⟩ := aux
  exact ⟨Q,Qback,base,ident,
    pair_one (d := fun a b => Classical.propDecidable (a = b)) l du,
    pair_one (d := fun a b => Classical.propDecidable (a = b)) r du,pivot,cut⟩

end Holant.Oracle.Chart.Weyl
