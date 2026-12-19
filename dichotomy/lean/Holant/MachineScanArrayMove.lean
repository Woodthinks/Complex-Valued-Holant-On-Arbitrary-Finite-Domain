import Holant.MachineScanFourMove
import Holant.MachineScanBend

/-! Change of coordinates for the two coupled exchanges. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section
namespace Holant.Oracle.Chart.Purify
open Matrix Channel Pauli
open scoped Kronecker

variable {X Y Z R I K : Type} [Fintype X] [DecidableEq X] [Fintype I] [CommRing K]


variable {X' Y' R' : Type} [Fintype X'] [DecidableEq X']
  {U : Matrix X' X K} {Q A B : Matrix (Pair X) (Pair X) K}
  {Q' A' B' : Matrix (Pair X') (Pair X') K}

def laid (U : Matrix X' X K) := U ⊗ₖ ((U ⊗ₖ U) ⊗ₖ U)

omit [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X'] in
theorem order_copies : (copies U).submatrix (order X') (order X) = laid U := by
  ext ⟨a,⟨b,c⟩,d⟩ ⟨i,⟨j,k⟩,l⟩
  simp only [copies,laid,Matrix.submatrix_apply,order,Equiv.coe_fn_mk,Matrix.kronecker_apply]
  ac_rfl

theorem stage₂_move (h : Q' * (U ⊗ₖ U) = (U ⊗ₖ U) * Q)
    (a : A' * (U ⊗ₖ U) = (U ⊗ₖ U) * A) (b : B' * (U ⊗ₖ U) = (U ⊗ₖ U) * B) (f : X → K) :
    stage₂ Q' A' B' (U *ᵥ f) * blanks U = laid U * stage₂ Q A B f := by
  have g : (stage Q' B' (U *ᵥ f)).submatrix (order X') id * blanks U =
      laid U * (stage Q B f).submatrix (order X) id := by
    conv_lhs => rhs; rw [← Matrix.submatrix_id_id (blanks U)]
    rw [← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      stage_move h b,← order_copies,Matrix.submatrix_mul_equiv]
  rw [stage₂,stage₂,Matrix.mul_assoc,g,← Matrix.mul_assoc,← Matrix.mul_assoc,laid]
  simp only [← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,a]

omit [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X'] in
theorem out_copies (e : X ≃ Y × R) (e' : X' ≃ Y' × R')
    {L : Matrix Y' Y K} {N : Matrix R' R K}
    (h : U.submatrix e'.symm e.symm = L ⊗ₖ N) :
    (laid U).submatrix (place e') (place e) = (L ⊗ₖ (U ⊗ₖ U)) ⊗ₖ (N ⊗ₖ U) := by
  ext ⟨⟨a,b,c⟩,d,l⟩ ⟨⟨i,j,k⟩,r,s⟩
  have g : U (e'.symm (a,d)) (e.symm (i,r)) = L a i * N d r :=
    congrArg (fun W : Matrix (Y' × R') (Y × R) K => W (a,d) (i,r)) h
  simp only [laid,Matrix.submatrix_apply,place,Equiv.coe_fn_mk,Matrix.kronecker_apply,g]
  ac_rfl

variable [Fintype Y] [Fintype R]

theorem array_move (e : X ≃ Y × R) (e' : X' ≃ Y' × R')
    {L : Matrix Y' Y K} {N : Matrix R' R K} {V : Matrix X X' K}
    (uv : U * V = 1) (l : U.submatrix e'.symm e.symm = L ⊗ₖ N)
    (h : Q' * (U ⊗ₖ U) = (U ⊗ₖ U) * Q)
    (a : A' * (U ⊗ₖ U) = (U ⊗ₖ U) * A) (b : B' * (U ⊗ₖ U) = (U ⊗ₖ U) * B) (f : X → K) :
    array e' Q' A' B' (U *ᵥ f) = (L ⊗ₖ (U ⊗ₖ U)) * array e Q A B f *
      ((N ⊗ₖ U)ᵀ ⊗ₖ blanks V) := by
  have v : blanks U * blanks V = 1 := by
    simp only [blanks,← Matrix.mul_kronecker_mul,uv,Matrix.one_mul,Matrix.one_kronecker_one]
  have q : stage₂ Q' A' B' (U *ᵥ f) = laid U * stage₂ Q A B f * blanks V := by
    rw [← stage₂_move h a b,Matrix.mul_assoc,v,Matrix.mul_one]
  unfold array
  rw [q]
  change bend ((laid U * stage₂ Q A B f * blanks V).submatrix (place e') id) = _
  rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ _ _ (place e).bijective,out_copies e e' l,
    Matrix.submatrix_id_id,bend_action]
  rfl

end Holant.Oracle.Chart.Purify
