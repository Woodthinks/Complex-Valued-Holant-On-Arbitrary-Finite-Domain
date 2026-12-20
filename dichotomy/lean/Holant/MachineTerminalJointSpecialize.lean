import Holant.MachineTerminalJointGaugeAction
import Holant.MachineScanLabels

/-! When the physical joint frame is available in the common valuation
ring, all its slot equations specialize to the searched sector. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Chart.Transfer.Along
open Matrix Descent JointFrame
open scoped Classical Kronecker

variable {D B Ω : Type} [Fintype D] [Fintype B] [Field Ω] {ν : Place Ω}

omit [Fintype D] [Fintype B] in
theorem stack {U : Matrix D B ℂ} {V : Matrix B D ℂ}
    {u : Matrix D B Ω} {v : Matrix B D Ω} (hu : Along ν U u) (hv : Along ν V v) :
    Along ν (JointFrame.stack U V) (JointFrame.stack u v) := by
  obtain ⟨A,rfl,rfl⟩ := hu
  obtain ⟨B,rfl,rfl⟩ := hv
  refine ⟨A ⊗ₖ Bᵀ,?_,?_⟩ <;>
    ext ⟨i,j⟩ ⟨a,b⟩ <;> simp [JointFrame.stack]

end Holant.Oracle.Chart.Transfer.Along

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Chart.Transfer Descent
open scoped Classical Kronecker

variable {I Ω : Type} [Fintype I] [DecidableEq I] [Field Ω] {ν : Place Ω}
  {A : I → Type} [∀ i,Fintype (A i)]

theorem canonicalSlot_along (i : I) (unit : (Fintype.card (Rest A i) : Ω) ≠ 0) :
    Along ν (canonicalSlot (A:=A) (K:=ℂ) i) (canonicalSlot (A:=A) (K:=Ω) i) := by
  have scale := (Scalar.nat ν (Fintype.card (Rest A i))).inv unit
  have embedding : Along ν (slotEmbedding (A:=A) (K:=ℂ) i) (slotEmbedding (A:=A) (K:=Ω) i) := by
    let E : Matrix (Word A × Word A) (A i × A i) ν.A :=
      (binaryEmbedding ν.A).submatrix ((Equiv.piSplitAt i A).prodCongr (Equiv.piSplitAt i A)) id
    refine ⟨E,?_,?_⟩ <;> ext x y <;> simp [slotEmbedding,E,binaryEmbedding,apply_ite]
  have transposed : Along ν (slotEmbedding (A:=A) (K:=ℂ) i)ᵀ (slotEmbedding (A:=A) (K:=Ω) i)ᵀ := by
    obtain ⟨E,hE,rE⟩ := embedding
    exact ⟨Eᵀ,congrArg Matrix.transpose hE,congrArg Matrix.transpose rE⟩
  exact embedding.mul (transposed.smul scale)

variable {D : Type} [Fintype D] [DecidableEq D]
  {P : Matrix D D ℂ} {Q : I → Matrix (D × D) (D × D) ℂ}
  {R : Matrix D D Ω} {S : I → Matrix (D × D) (D × D) Ω}
  {U : Matrix D (Word A) ℂ} {V : Matrix (Word A) D ℂ}
  {u : Matrix D (Word A) Ω} {v : Matrix (Word A) D Ω}

omit [DecidableEq D] in
theorem Fits.specialize (h : Fits P Q canonicalSlot U V)
    (p : Along ν P R) (q : ∀ i,Along ν (Q i) (S i))
    (hu : Along ν U u) (hv : Along ν V v)
    (unit : ∀ i,(Fintype.card (Rest A i) : Ω) ≠ 0) :
    Fits R S canonicalSlot u v := by
  have one : Along ν (1 : Matrix (Word A) (Word A) ℂ) (1 : Matrix (Word A) (Word A) Ω) :=
    ⟨1,by ext; simp [Matrix.one_apply,apply_ite],by ext; simp [Matrix.one_apply,apply_ite]⟩
  refine ⟨?_,?_,fun i => ?_⟩
  · exact Images.same_value (h.project ▸ hu.mul hv) p
  · exact Images.same_value (h.inverse ▸ hv.mul hu) one
  · have eq := ((Along.stack hu hv).mul (canonicalSlot_along i (unit i))).mul (Along.stack hv hu)
    exact (Images.same_value (h.slots i ▸ eq) (q i)).symm

end Holant.Oracle.Chart.JointFrame
