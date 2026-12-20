import Holant.MachineTerminalCanonicalSlots

/-! Transposing the two rational slot matrices exchanges their roles
with the spectator-cardinality normalization made explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)]

theorem slotReadback_transpose (i : I) :
    (slotReadback (A := A) (K := K) i)ᵀ =
      (Fintype.card (Rest A i) : K)⁻¹ • slotEmbedding i := by
  rw [slotReadback,Matrix.transpose_smul,Matrix.transpose_transpose]

theorem slotEmbedding_transpose (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) :
    (slotEmbedding (A := A) (K := K) i)ᵀ =
      (Fintype.card (Rest A i) : K) • slotReadback i := by
  rw [slotReadback,smul_smul,mul_inv_cancel₀ unit,one_smul]

end Holant.Oracle.Chart.JointFrame
