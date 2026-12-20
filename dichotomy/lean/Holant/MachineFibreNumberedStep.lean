import Holant.MachineFibreNumberedLift
import Holant.MachineFibrePairClear

/-! An invertible sampled column, transported on its two actual alphabets,
gives the compact transition. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
noncomputable section

namespace Holant.Oracle.Transfer.ActualVisits
open Matrix Tour ClassicalSum.Cycle ClassicalSum.Cycle.Transition Oracle.Chart.Transfer
open scoped Classical

variable {X I L Ω D : Type} [Field L] [Field Ω] [Fintype D]
  {m n t r : ℕ} {T : Local X I n t r L} {G : Guide n t} {x : X}
  (A : ActualVisits T G x) (e : Fin m ↪o Fin n)
  (num : Fin r ≃ D × D) (j : L →+* Ω)
  {letters : End m → Type} [∀ s,Fintype (letters s)]
  (lift : ∀ s,SlotLift (A.slotProjector e num j s) (letters s))

theorem pureStep_of_numbered (s u : End m)
    {R B : Type} [Fintype R] [Fintype B] [DecidableEq R] {P Q : Matrix (Fin r) (Fin r) L}
    (S : SlotLift P R) (U : SlotLift Q B) (align : R ≃ B)
    (a : letters s ≃ R) (b : letters u ≃ B)
    (left : SlotLift.Numbered j num S (lift s) a) (right : SlotLift.Numbered j num U (lift u) b)
    (M : Matrix R B L) (N : Matrix R R L)
    (inverse : M.submatrix id align * N = 1 ∧ N * M.submatrix id align = 1)
    (transfer : A.transfer (End.onWires e s) (End.onWires e u) =
      C (S.bridge (U.retype align) (M.submatrix id align) N)
        ((U.retype align).bridge S N (M.submatrix id align)))
    (entry : letters s → letters u → Ω)
    (sample : ∃ c : Ω,c ≠ 0 ∧ ∀ i k,entry i k = c * j (M (a i) (b k))) :
    A.PureStep e num j lift s u entry := by
  let q := b.trans align.symm
  let F := (M.submatrix id align).map j
  let H := N.map j
  have fh : F * H = 1 := by
    unfold F H
    rw [← Matrix.map_mul, inverse.1,Matrix.map_one] <;> simp
  have hf : H * F = 1 := by
    unfold F H
    rw [← Matrix.map_mul,inverse.2,Matrix.map_one] <;> simp
  refine ⟨F.submatrix a q,H.submatrix q a,?_,?_,?_,?_⟩
  · rw [Matrix.submatrix_mul_equiv,fh,Matrix.submatrix_one_equiv]
  · rw [Matrix.submatrix_mul_equiv,hf,Matrix.submatrix_one_equiv]
  · unfold slotTransfer
    rw [transfer]
    exact left.transfer (right.retype align) (M.submatrix id align) N
  · obtain ⟨c,hc,eq⟩ := sample
    refine ⟨c,hc,fun i k => ?_⟩
    simp only [eq,F,q,Matrix.submatrix_apply,Matrix.map_apply,id_eq,Equiv.trans_apply,
      Equiv.apply_symm_apply]

end Holant.Oracle.Transfer.ActualVisits
