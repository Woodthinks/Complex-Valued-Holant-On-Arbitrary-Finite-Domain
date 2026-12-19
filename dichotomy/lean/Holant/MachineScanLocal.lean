import Holant.MachineScanGauge

/-! A projected primal flattening in local coordinates. Right inverses
of the column transformations are sufficient for all support tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix Channel Pauli Descent
open scoped Kronecker Classical

variable {X Y Z R I J K Ω : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype R]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [DecidableEq R] [Field K] [Field Ω]

namespace BasisMap
open Images

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {u : BasisMap X Y Ω} {a : BasisMap A B Ω} {n : BasisMap Z R Ω}
  {w : X ≃ A × Z} {w' : Y ≃ B × R} {c : Ω}

theorem flat_push (h : u.u.submatrix w'.symm w.symm = a.u ⊗ₖ n.u)
    (x : X → Ω) : flat w' (u.u *ᵥ x) = a.u * flat w x * n.uᵀ := by
  ext i j
  rw [flat,Matrix.of_apply,Matrix.mulVec,dotProduct,← Equiv.sum_comp w.symm,Fintype.sum_prod_type]
  simp only [flat,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
    rw [← Matrix.submatrix_apply u.u w'.symm w.symm (i,j) (k,l),h,Matrix.kronecker_apply]
    ac_rfl

theorem flat_weight (h : u.u.submatrix w'.symm w.symm = a.u ⊗ₖ n.u)
    (t : Matrix X X Ω) (x : X → Ω) :
    flat w' (u.push t *ᵥ (c • (u.u *ᵥ x))) =
      a.u * flat w (t *ᵥ x) * (c • n.uᵀ) := by
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,u.push_u,← Matrix.mulVec_mulVec,
    Matrix.mul_smul,← flat_push h]
  rfl

theorem flat_range (h : u.u.submatrix w'.symm w.symm = a.u ⊗ₖ n.u)
    {t : Matrix X X Ω} {x : X → Ω} {P : Matrix A A Ω}
    (hc : c ≠ 0) (z : Images.Range (flat w (t *ᵥ x)) P) :
    Images.Range (flat w' (u.push t *ᵥ (c • (u.u *ᵥ x)))) (a.push P) := by
  obtain ⟨T,t'⟩ := z.spans
  rw [flat_weight h]
  let W := c • n.uᵀ
  let R' := c⁻¹ • n.vᵀ
  have wr : W * R' = 1 := by
    simp only [W,R',Matrix.smul_mul,Matrix.mul_smul,← Matrix.transpose_mul,n.vu,
      Matrix.transpose_one,smul_smul,inv_mul_cancel₀ hc,one_smul]
  refine ⟨?_,R' * T * a.v,?_⟩
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,push_u,Matrix.mul_assoc _ P,z.acts]
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ _ R']
  change a.u * _ * (W * R') * T * _ = _
  rw [wr,Matrix.mul_one,Matrix.mul_assoc _ _ T,t']
  rfl

theorem push_scan [Fintype I] (h : u.u.submatrix w'.symm w.symm = a.u ⊗ₖ n.u)
    {t : J → Matrix X X Ω} {x : X → Ω} {P : Matrix A A Ω}
    {Q : J → Matrix A A Ω} {E : I → Matrix A A Ω}
    (hc : c ≠ 0) (z : Images.Scan (fun j => flat w (t j *ᵥ x)) P Q)
    (l : Enumerates Q E) (s : ∑ i, E i = P) :
    Images.Scan (fun j => flat w' (u.push (t j) *ᵥ (c • (u.u *ᵥ x))))
      (a.push P) (fun j => a.push (Q j)) := by
  have r := a.push_listing l
  exact Images.Scan.of_cut (by rw [← push_sum,s]) r.cut
    (fun j => flat_range h hc (z.support j)) r.every r.all

end BasisMap
end Holant.Oracle.Chart.Transfer
