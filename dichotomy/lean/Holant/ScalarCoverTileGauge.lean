import Holant.MachineTerminalTileCoordinates

/-! A change of frame can use different spin numberings on its
input (the finite book) and output (the joint-word reader).
Both numberings can be chosen independently for each real slot. -/

set_option autoImplicit false
set_option maxHeartbeats 220000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {K I R J : Type} [Field K] [Fintype I] [Fintype R] [Fintype J]
  {B : I → Type} {D : R → Type} {A H : J → Type}
  [∀ i,Fintype (B i)] [∀ i,Fintype (D i)] [∀ j,Fintype (A j)] [∀ j,Fintype (H j)]

theorem tileChange_of_positions
    (p : R ⊕ (J ⊕ J) ≃ I) (u v : ∀ j,B (p j) ≃ TileAxes D A H j)
    (L : ∀ i,Matrix (B i) (B i) K)
    (U : ∀ i,Matrix (D i) (D i) K) (S : ∀ j,Matrix (A j) (A j) K)
    (T : ∀ j,Matrix (H j) (H j) K)
    (action : ∀ j,tileMatrices U S T j = (L (p j)).submatrix (v j).symm (u j).symm)
    (f : (∀ i,B i) → K) (a : (∀ i,D i) → (∀ j,A j) → (∀ j,H j) → K)
    (native : ∀ r x y,f ((positions p u).symm (tileWord r x y)) = a r x y)
    (q : ∀ i,B i) (r : ∀ i,D i) (x : ∀ j,A j) (y : ∀ j,H j)
    (target : positions p v q = tileWord r x y) :
    (kron L *ᵥ f) q = tileChange U S T a r x y := by
  refine Eq.trans ?_ (tileChange_kron U S T a r x y)
  apply Fintype.sum_equiv (positions p u)
  intro w
  apply congrArg₂ (· * ·)
  · rw [← target]
    symm
    apply Fintype.prod_equiv p
    intro j
    change tileMatrices U S T j (v j (q (p j))) (u j (w (p j))) = _
    rw [action,Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · let z := positions p u w
    have h := native (tileWords z).1 (tileWords z).2.1 (tileWords z).2.2
    have read : tileWord (tileWords z).1 (tileWords z).2.1 (tileWords z).2.2 = z :=
      tileWords.symm_apply_apply _
    rw [read] at h
    dsimp only [z] at h
    rw [Equiv.symm_apply_apply] at h
    exact h

theorem rebase_inverse {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P] [DecidableEq Q]
    {M N : Matrix P P K} (h : M * N = 1) (u v : P ≃ Q) :
    M.submatrix v.symm u.symm * N.submatrix u.symm v.symm = 1 := by
  rw [Matrix.submatrix_mul_equiv,h,Matrix.submatrix_one_equiv]

end Holant.Oracle.Chart.Weyl
