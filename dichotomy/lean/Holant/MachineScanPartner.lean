import Holant.MachineScanMatched

/-! A transporter computable from the second marginal and its inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli
open scoped Kronecker ComplexOrder MatrixOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y]
  {F : Matrix (X × Y) Z ℂ} {G : Matrix Z (X × Y) ℂ}
  {c : ℂ} {P D : Channel.Op X} {S T : Channel.Op Y}

theorem second_image (hc : c ≠ 0) (g : G = c • Fᴴ)
    (hs : S * right (F * G) = right (F * G)) :
    ((1 : Channel.Op X) ⊗ₖ S) * F = F := by
  let R := Matrix.of fun (i : Y) (t : X × Z) => F (t.1,i) t.2
  have e : right (F * G) = c • (R * Rᴴ) := by
    rw [g,Matrix.mul_smul]
    ext i j
    simp only [right,Matrix.of_apply,Matrix.mul_apply,Matrix.smul_apply,
      Matrix.conjTranspose_apply,smul_eq_mul,Fintype.sum_prod_type,R,Finset.mul_sum]
  rw [e,Matrix.mul_smul,smul_right_inj hc] at hs
  have h : (S - 1) * (R * Rᴴ) = 0 := by rw [Matrix.sub_mul,hs,Matrix.one_mul,sub_self]
  rw [Matrix.mul_self_mul_conjTranspose_eq_zero,Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at h
  ext ⟨x,i⟩ j
  have q := congrArg (fun U : Matrix Y (X × Z) ℂ => U i (x,j)) h
  simpa [R,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul] using q

theorem canonical (hc : c ≠ 0) (g : G = c • Fᴴ)
    (hs : S * right (F * G) = right (F * G))
    (ht : right (F * G) * T = S) (h : Supported F P D) :
    (D ⊗ₖ (1 : Channel.Op Y)) * F =
      ((1 : Channel.Op X) ⊗ₖ partner (F * G) T D) * F := by
  obtain ⟨_,E,z⟩ := h
  have hd : partner (F * G) T D = E * S := by
    rw [partner,← Matrix.mul_assoc,z,Matrix.mul_assoc]
    have l : lastTrace (((1 : Channel.Op X) ⊗ₖ E) * (F * G)) = E * lastTrace (F * G) :=
      partial_second E (F * G)
    rw [l,Matrix.mul_assoc]
    exact congrArg (E * ·) ht
  have h₁ : ((1 : Channel.Op X) ⊗ₖ (E * S)) =
      ((1 : Channel.Op X) ⊗ₖ E) * ((1 : Channel.Op X) ⊗ₖ S) := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rw [z,hd,h₁,Matrix.mul_assoc,second_image hc g hs]

end Holant.Oracle.Chart.Transfer
