import Holant.MachineTerminalIntegralBlock
import Holant.ChannelFlagCoordinate

/-! A playback sector mask has a canonical integral coordinate frame,
including the empty mask. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Chart.Transfer Descent Channel.Filtration.Controlled
open scoped Classical

variable {D Ω : Type} [Fintype D] [DecidableEq D] [Field Ω] (ν : Place Ω)
  (mask : D → Prop) [DecidablePred mask]

abbrev MaskCarrier := {i : D // mask i}

def maskFrameU : Matrix D (MaskCarrier mask) ν.A :=
  fun i j => if i = j.val then 1 else 0

def maskFrameV : Matrix (MaskCarrier mask) D ν.A := (maskFrameU ν mask)ᵀ

omit [Fintype D] [DecidablePred mask] in
theorem maskFrame_source :
    (maskFrameU ν mask).map ν.A.subtype = inc ℂ (Function.Embedding.subtype mask) := by
  ext i j
  by_cases h : i = j.val <;> simp [maskFrameU,inc,h]

omit [Fintype D] [DecidablePred mask] in
theorem maskFrame_residue :
    (maskFrameU ν mask).map ν.reduce = inc Ω (Function.Embedding.subtype mask) := by
  ext i j
  by_cases h : i = j.val <;> simp [maskFrameU,inc,h]

theorem maskFrame_project : maskFrameU ν mask * maskFrameV ν mask =
    Matrix.diagonal (fun i => if mask i then 1 else 0) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply,Matrix.diagonal_apply]
  by_cases hi : mask i
  · rw [Finset.sum_eq_single (⟨i,hi⟩ : MaskCarrier mask)]
    · by_cases same : i = j
      · subst j
        simp [maskFrameU,maskFrameV,hi]
      · simp [maskFrameU,maskFrameV,same,Ne.symm same]
    · intro k _ ne
      have absent : i ≠ k.val := fun h => ne (Subtype.ext h.symm)
      simp [maskFrameU,absent]
    · simp
  · simp only [ite_eq_right hi,ite_self]
    apply Finset.sum_eq_zero
    intro k _
    have absent : i ≠ k.val := fun h => hi (h.symm ▸ k.property)
    simp [maskFrameU,absent]

omit [DecidablePred mask] in
theorem maskFrame_inverse : maskFrameV ν mask * maskFrameU ν mask = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single i.val]
  · by_cases same : i = j
    · subst j
      simp [maskFrameV,maskFrameU]
    · have different : i.val ≠ j.val := fun h => same (Subtype.ext h)
      simp [maskFrameV,maskFrameU,same,different]
  · intro k _ ne
    simp [maskFrameV,maskFrameU,ne]
  · simp

omit [Fintype D] [DecidablePred mask] in
theorem maskFrame_along :
    Along ν (inc ℂ (Function.Embedding.subtype mask)) (inc Ω (Function.Embedding.subtype mask)) ∧
    Along ν (inc ℂ (Function.Embedding.subtype mask))ᵀ (inc Ω (Function.Embedding.subtype mask))ᵀ := by
  constructor
  · exact ⟨maskFrameU ν mask,maskFrame_source ν mask,maskFrame_residue ν mask⟩
  · refine ⟨maskFrameV ν mask,?_,?_⟩
    · exact congrArg Matrix.transpose (maskFrame_source ν mask)
    · exact congrArg Matrix.transpose (maskFrame_residue ν mask)

end Holant.Oracle.Chart.JointFrame
