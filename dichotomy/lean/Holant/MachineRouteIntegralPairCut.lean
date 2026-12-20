import Holant.MachineTerminalNativeProbe
import Holant.MachineRouteLineField

/-! The one-line property descends through the same integral place,
and a nonzero flattened column supplies the physical pair cut. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change Oracle.Transfer
open scoped Classical

variable {I O K : Type} [Fintype I] [DecidableEq I] [CommRing O] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)

omit [Fintype I] [DecidableEq I] [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)] in
/-- The complex representative and residue representative use one
integral matrix; only the residue nonzero condition is separate. -/
theorem oneLine_of_integral {C : Type} (φ : O →+* ℂ) (ψ : O →+* K)
    (injective : Function.Injective φ) (F : Matrix (D i × D i) C O)
    (source : OneLine (F.map φ)) (live : F.map ψ ≠ 0) : OneLine (F.map ψ) := by
  refine ⟨live,?_⟩
  intro a b c d
  have eq : F a c * F b d = F a d * F b c := by
    apply injective
    simpa only [map_mul,Matrix.map_apply] using source.2 a b c d
  simpa only [map_mul,Matrix.map_apply] using congrArg ψ eq

/-- A prescribed nonzero column of a one-line tensor is itself a pair
factor; this keeps its previously constructed reciprocal. -/
theorem oneLine_selected_pair_cut (f : Config D → K)
    (line : OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ())))
    (z : PairRest (D := D) i j) (live : readPairColumn i j different f z ≠ 0) :
    ∃ base : Config D,readPairColumn i j different f z (base i) (base j) ≠ 0 ∧
      ∀ x y,(∀ t,t ≠ i → t ≠ j → x t = y t) →
        f x * readPairColumn i j different f z (y i) (y j) =
        f y * readPairColumn i j different f z (x i) (x j) := by
  have entry : ∃ a b,readPairColumn i j different f z a b ≠ 0 := by
    by_contra none
    apply live
    ext a b
    exact not_not.mp (fun h => none ⟨a,b,h⟩)
  obtain ⟨a,b,h⟩ := entry
  let base := (pairWord (D := D) i j different).symm ((a,b),z)
  refine ⟨base,?_,?_⟩
  · obtain ⟨hi,hj,_⟩ := pairWord_coordinates (D := D) i j different a b z
    simpa [base,hi,hj] using h
  · intro x y same
    let restX : PairRest (D := D) i j := fun t => x t.val
    let restY : PairRest (D := D) i j := fun t => y t.val
    have rest : restX = restY := by
      funext t
      have ne : t.val ≠ i ∧ t.val ≠ j := by simpa using t.property
      exact same t.val ne.1 ne.2
    have restoreX : (pairWord (D := D) i j different).symm ((x i,x j),restX) = x :=
      (pairWord (D := D) i j different).symm_apply_apply x
    have restoreY : (pairWord (D := D) i j different).symm ((y i,y j),restX) = y := by
      rw [rest]
      exact (pairWord (D := D) i j different).symm_apply_apply y
    have h := line.2 (x i,align.symm (x j)) (y i,align.symm (y j)) restX z
    simpa [flattenPair,readPairColumn,Equiv.apply_symm_apply,restoreX,restoreY,mul_comm] using h

theorem oneLine_pair_cut (f : Config D → K)
    (line : OneLine (Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()))) :
    ∃ (base : Config D) (M : Matrix (D i) (D j) K),
      M (base i) (base j) ≠ 0 ∧
      ∀ x y,(∀ t,t ≠ i → t ≠ j → x t = y t) →
        f x * M (y i) (y j) = f y * M (x i) (x j) := by
  have live : ∃ z : PairRest (D := D) i j, readPairColumn i j different f z ≠ 0 := by
    by_contra! dead
    apply line.1
    ext a z
    exact congrFun (congrFun (dead z) a.1) (align a.2)
  obtain ⟨z,hz⟩ := live
  obtain ⟨base,hbase,hcut⟩ := oneLine_selected_pair_cut i j different align f line z hz
  exact ⟨base,readPairColumn i j different f z,hbase,hcut⟩

end Holant.Oracle.Chart.Weyl
