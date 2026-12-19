import Holant.MachineScanPrimal

/-! Naturality of synchronization and the auxiliary inputs. -/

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

def copies (U : Matrix X' X K) := (U ⊗ₖ U) ⊗ₖ (U ⊗ₖ U)
def blanks (U : Matrix X' X K) := (U ⊗ₖ U) ⊗ₖ ((1 : Matrix Unit Unit K) ⊗ₖ U)

omit [Fintype X] [Fintype X'] [DecidableEq X] [DecidableEq X'] in
theorem weave_copies : (copies U).submatrix (weave X') (weave X) = copies U := by
  ext ⟨⟨x,y⟩,a,b⟩ ⟨⟨p,q⟩,r,s⟩
  simp only [copies,Matrix.submatrix_apply,weave,Equiv.coe_fn_mk,Matrix.kronecker_apply]
  ac_rfl

theorem quad_move (h : Q' * (U ⊗ₖ U) = (U ⊗ₖ U) * Q) :
    quad Q' * copies U = copies U * quad Q := by
  have g : (Q' ⊗ₖ (1 : Matrix (Pair X') (Pair X') K)) * copies U =
      copies U * (Q ⊗ₖ (1 : Matrix (Pair X) (Pair X) K)) := by
    rw [copies,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h,
      Matrix.one_mul,Matrix.mul_one]
  have r : (Q' ⊗ₖ (1 : Matrix (Pair X') (Pair X') K)).submatrix (weave X') (weave X') *
      copies U = copies U * (Q ⊗ₖ (1 : Matrix (Pair X) (Pair X) K)).submatrix (weave X) (weave X) := by
    rw [← weave_copies (U := U),Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,g]
  rw [quad,quad,Matrix.mul_assoc,r,← Matrix.mul_assoc,← Matrix.mul_assoc,copies,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h]

theorem raw_move (h : Q' * (U ⊗ₖ U) = (U ⊗ₖ U) * Q) (f : X → K) :
    raw Q' (U *ᵥ f) * blanks U = copies U * raw Q f := by
  have g : ((1 : Matrix (Pair X') (Pair X') K) ⊗ₖ
      (ket (U *ᵥ f) ⊗ₖ (1 : Matrix X' X' K))) * blanks U =
      copies U * ((1 : Matrix (Pair X) (Pair X) K) ⊗ₖ (ket f ⊗ₖ (1 : Matrix X X K))) := by
    have a : ket (U *ᵥ f) = U * ket f := rfl
    simp only [copies,blanks,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,a]
  rw [raw,raw,Matrix.mul_assoc,g,← Matrix.mul_assoc,quad_move h,Matrix.mul_assoc]

theorem stage_move (h : Q' * (U ⊗ₖ U) = (U ⊗ₖ U) * Q)
    (b : B' * (U ⊗ₖ U) = (U ⊗ₖ U) * B) (f : X → K) :
    stage Q' B' (U *ᵥ f) * blanks U = copies U * stage Q B f := by
  rw [stage,stage,Matrix.mul_assoc,raw_move h,← Matrix.mul_assoc,← Matrix.mul_assoc,copies,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,b,Matrix.one_mul,Matrix.mul_one]

end Holant.Oracle.Chart.Purify
