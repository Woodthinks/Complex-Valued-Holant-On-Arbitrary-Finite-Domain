import Holant.ResidueTerminalRawSlot
import Holant.MachineTerminalProductSlotEmbedding

/-! A physical product sector frame acts on the raw rectangular slot
through the corresponding local factor only. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Oracle.Chart.JointFrame Oracle.Chart.Weyl
open scoped Classical

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {A : I → Type} [∀ i,Fintype (A i)] [∀ i,DecidableEq (A i)] [∀ i,Nonempty (A i)]

omit [DecidableEq D] in
theorem raw_chart_left_frame (g : Matrix D D ℂ) (U : Matrix D (Word A) ℂ) (i : I) :
    stack g gᴴ * raw (Slot.chart U i) = raw (Slot.chart (g * U) i) := by
  rw [raw_chart_slotEmbedding,raw_chart_slotEmbedding,Matrix.conjTranspose_mul,
    ← stack_mul,Matrix.mul_assoc]

omit [Fintype D] [DecidableEq D] in
/-- The sector-wide unit phase cancels, including for a one-slot or an
empty-spectator sector. -/
theorem raw_chart_product_gauge (E : Matrix D (Word A) ℂ)
    (X : ∀ i,Matrix (A i) (A i) ℂ)
    (unitary : ∀ i,X i * (X i)ᴴ = 1)
    (phaseCoeff : ℂ) (phase : star phaseCoeff * phaseCoeff = 1) (i : I) :
    raw (Slot.chart (phaseCoeff • (E * kron X)) i) =
      (stack E Eᴴ * slotEmbedding (A := A) i) * stack (X i) (X i)ᴴ := by
  let Z (i : I) := (X i)ᴴ
  have phase' : phaseCoeff * star phaseCoeff = 1 := by simpa [mul_comm] using phase
  have phaseStack (U : Matrix D (Word A) ℂ) :
      stack (phaseCoeff • U) (phaseCoeff • U)ᴴ = stack U Uᴴ := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [stack,Matrix.kronecker_apply,Matrix.transpose_apply,
      Matrix.conjTranspose_smul,Matrix.smul_apply,smul_eq_mul]
    rw [show (phaseCoeff * U a c) * (star phaseCoeff * Uᴴ d b) =
      (phaseCoeff * star phaseCoeff) * (U a c * Uᴴ d b) by ring,phase',one_mul]
  rw [raw_chart_slotEmbedding,phaseStack,Matrix.conjTranspose_mul]
  erw [Change.kron_star X]
  change stack (E * kron X) (kron Z * Eᴴ) * slotEmbedding i = _
  rw [show stack (E * kron X) (kron Z * Eᴴ) =
      stack E Eᴴ * stack (kron X) (kron Z) from by rw [stack_mul],
    Matrix.mul_assoc,product_slotEmbedding X Z (fun t => (unitary t).trans (by
      congr!)) i,Matrix.mul_assoc]

omit [DecidableEq D] in
theorem raw_chart_playback_gauge (g : Matrix D D ℂ) (U E : Matrix D (Word A) ℂ)
    (X : ∀ i,Matrix (A i) (A i) ℂ)
    (unitary : ∀ i,X i * (X i)ᴴ = 1)
    (phaseCoeff : ℂ) (phase : star phaseCoeff * phaseCoeff = 1) (columns : g * U = phaseCoeff • (E * kron X)) (i : I) :
    stack g gᴴ * raw (Slot.chart U i) =
      (stack E Eᴴ * slotEmbedding (A := A) i) * stack (X i) (X i)ᴴ := by
  rw [raw_chart_left_frame,columns,raw_chart_product_gauge E X unitary phaseCoeff phase i]

end Holant.Pauli.Slot.Hilbert
