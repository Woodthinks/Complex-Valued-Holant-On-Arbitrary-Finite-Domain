import Holant.MachineTerminalRetainedSlice
import Holant.MachineTerminalNativeProbe

/-! Flattening after an independent slot gauge is left multiplication
on the selected pair and right multiplication on all spectator slots. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Pauli.Change
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {D : I → Type} [∀ i,Fintype (D i)] [∀ i,Nonempty (D i)]
  (i j : I) (different : i ≠ j) (align : D i ≃ D j)
  (U : ∀ t,Matrix (D t) (D t) K)

def pairGauge : Matrix (D i × D i) (D i × D i) K :=
  fun a b => U i a.1 b.1 * U j (align a.2) (align b.2)

def restGauge : Matrix (PairRest (D := D) i j) (PairRest (D := D) i j) K :=
  (kron (fun t : ({i,j}ᶜ : Finset I) => U t.val))ᵀ

theorem flattenPair_kron (f : Config D → K) :
    Matrix.of (flattenPair i j different (f := fun _ : Unit => kron U *ᵥ f) align ()) =
      pairGauge i j align U *
        Matrix.of (flattenPair i j different (f := fun _ : Unit => f) align ()) *
          restGauge i j U := by
  ext a z
  let p := pairWord (D := D) i j different
  let x := p.symm ((a.1,align a.2),z)
  obtain ⟨xi,xj,xrest⟩ := pairWord_coordinates (D := D) i j different a.1 (align a.2) z
  let term (q : (D i × D j) × PairRest (D := D) i j) :=
    (U i a.1 q.1.1 * U j (align a.2) q.1.2) *
      f (p.symm q) * (∏ k : ({i,j}ᶜ : Finset I),U k.val (z k) (q.2 k))
  have regroup : (kron U *ᵥ f) x = ∑ q,term q := by
    change (∑ y : Config D,(∏ k,U k (x k) (y k)) * f y) = _
    symm
    apply Fintype.sum_equiv p.symm
    intro q
    let y := p.symm q
    obtain ⟨yi,yj,yrest⟩ := pairWord_coordinates (D := D) i j different q.1.1 q.1.2 q.2
    have prod : (∏ k,U k (x k) (y k)) = U i a.1 q.1.1 * U j (align a.2) q.1.2 *
        ∏ k : ({i,j}ᶜ : Finset I),U k.val (z k) (q.2 k) := by
      rw [← Finset.prod_mul_prod_compl {i,j} (fun k => U k (x k) (y k)),
        Finset.prod_insert (by simpa using different),Finset.prod_singleton,← Finset.prod_coe_sort]
      rw [show x i = a.1 from xi,show x j = align a.2 from xj,
        show y i = q.1.1 from yi,show y j = q.1.2 from yj]
      apply congrArg (U i a.1 q.1.1 * U j (align a.2) q.1.2 * ·)
      apply Finset.prod_congr rfl
      intro k hk
      exact congrArg₂ (U k.val) (xrest k) (yrest k)
    change term q = (∏ k,U k (x k) (y k)) * f y
    rw [prod]
    simp only [term,y]
    ring
  change (kron U *ᵥ f) x = _
  rw [regroup,Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Matrix.mul_apply,pairGauge,restGauge,Matrix.transpose_apply,kron,Matrix.of_apply,
    flattenPair,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  symm
  apply Fintype.sum_equiv ((Equiv.refl (D i)).prodCongr align)
  intro q
  rfl

end Holant.Oracle.Chart.Weyl
