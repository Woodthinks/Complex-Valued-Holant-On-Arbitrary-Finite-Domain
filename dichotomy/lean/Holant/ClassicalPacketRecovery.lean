import Holant.ClassicalControlledBlockCopy

/-! A complete rank-one packet is a fixed point of the normalized clasp
construction used to recover the line-copy gate. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Conditional
open Matrix Channel Display Channel.Filtration.ReplayOp
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I] [Nonempty I]
  {E : I → Op X} (h : Sectors E) (traceOne : ∀ i,trace (E i) = 1)

def copyTable : Op (X × X) := Register.control E E

include h in
omit [DecidableEq X] [Nonempty I] in
theorem copyTable_positive : (copyTable (E := E)).PosSemidef := by
  change (∑ i,E i ⊗ₖ E i).PosSemidef
  exact Matrix.posSemidef_sum _ fun i _ => h.square.positive i

include h in
omit [DecidableEq X] [Nonempty I] in
theorem copyTable_idem : copyTable (E := E) * copyTable (E := E) = copyTable (E := E) := by
  change (∑ i,E i ⊗ₖ E i) * (∑ i,E i ⊗ₖ E i) = ∑ i,E i ⊗ₖ E i
  exact h.square.sum_idem

include traceOne in
omit [DecidableEq X] [Nonempty I] in
theorem copyTable_left : Channel.left (copyTable (E := E)) = ∑ i,E i := by
  simp [copyTable,Register.control,left_sum,left_tensor,traceOne]

include traceOne in
omit [DecidableEq X] [Nonempty I] in
theorem copyTable_trace : trace (copyTable (E := E)) = (Fintype.card I : ℂ) := by
  simp [copyTable,Register.control,Matrix.trace_sum,Matrix.trace_kronecker,traceOne]

omit [Nonempty I] in
theorem copyTable_fixed :
    powerAt (copyTable_positive h) 0 = copyTable (E := E) := by
  have support : SupportOf (copyTable (E := E)) (copyTable (E := E)) :=
    ⟨(copyTable_positive h).isHermitian.eq,copyTable_idem h,fun _ zero => zero⟩
  exact (support.eq_powerAt (copyTable_positive h)).symm

/-- Trace normalization followed by the inverse left marginal recovers
the original copy table exactly. -/
theorem copyTable_left_normalize :
    let C := copyTable (E := E)
    let W := (trace C)⁻¹ • C
    let hp : W.PosSemidef := by
      dsimp only [W]
      rw [copyTable_trace traceOne]
      exact (copyTable_positive h).smul (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card I)))
    (powerAt (Channel.left_pos hp) (-1) ⊗ₖ (1 : Op X)) * W = C := by
  let C := copyTable (E := E)
  let n : ℂ := Fintype.card I
  have npos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have nzero : n ≠ 0 := npos.ne'
  have tr : trace C = n := copyTable_trace traceOne
  have left : Channel.left C = ∑ i,E i := copyTable_left traceOne
  have fix : (((∑ i,E i) : Op X) ⊗ₖ (1 : Op X)) * C = C := by
    simp only [C,copyTable,Register.control,Matrix.mul_sum,← Matrix.mul_kronecker_mul,
      h.sum_fix,Matrix.one_mul]
  have inv := diag_inv h (f := fun _ => n⁻¹) (fun _ => inv_pos.mpr npos)
  let W := (trace C)⁻¹ • C
  have scale : W = n⁻¹ • C := by unfold W; rw [tr]
  have hp : W.PosSemidef := by
    rw [scale]
    exact (copyTable_positive h).smul (inv_nonneg.mpr npos.le)
  have he : Channel.left W = Display.diag E (fun _ => n⁻¹) := by
    rw [scale,Channel.left_smul,left]
    simp [Display.diag,Finset.smul_sum]
  have leftInv : powerAt (Channel.left_pos hp) (-1) = n • (∑ i,E i) := by
    rw [History.power_eq (Channel.left_pos hp)
      (Display.diag_pos h (f := fun _ => n⁻¹) (fun _ => (inv_pos.mpr npos).le)) he (-1),inv]
    simp [Display.diag,Finset.smul_sum]
  change (powerAt (Channel.left_pos hp) (-1) ⊗ₖ (1 : Op X)) * W = C
  rw [leftInv,scale,Matrix.smul_kronecker,Matrix.smul_mul,Matrix.mul_smul,fix,smul_smul,
    mul_inv_cancel₀ nzero,one_smul]

end Holant.Pauli.Conditional
