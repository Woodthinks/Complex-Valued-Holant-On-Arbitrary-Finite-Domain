import Holant.MachineRouteFlatDensity
import Holant.MachineRouteValuedDensity

/-! A protected full pairing transfers a scalar identity density
without separately lifting its unknown scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer
open Matrix Chart Chart.Transfer Holant.Descent
open scoped Classical

variable {D C Ω : Type} [Fintype D] [DecidableEq D] [Nonempty D] [Fintype C] [Field Ω]
  {ν : Place Ω} {F : Matrix (D × D) C ℂ} {G : Matrix C (D × D) ℂ}
  {f : Matrix (D × D) C Ω} {g : Matrix C (D × D) Ω} {c : ℂ}

/-- Reading any diagonal coefficient gives the scalar lift; the live
whole-row pairing proves that its reduction is nonzero. -/
theorem identity_density_of_live_trace (hf : Along ν F f) (hg : Along ν G g)
    (eq : F * G = c • (1 : Matrix (D × D) (D × D) ℂ))
    (live : (f*g).trace ≠ 0) :
    ∃ s : Ω,s ≠ 0 ∧ f*g = s • (1 : Matrix (D × D) (D × D) Ω) := by
  obtain ⟨H,hSource,hTarget⟩ := hf.mul hg
  let d : D := Classical.choice inferInstance
  let q : D × D := (d,d)
  let s := ν.reduce (H q q)
  have scalar : Scalar ν c s := by
    refine ⟨H q q,?_,rfl⟩
    have h := congrFun (congrFun hSource q) q
    rw [eq] at h
    simpa using h
  have transfer : Along ν (c • (1 : Matrix (D × D) (D × D) ℂ))
      (s • (1 : Matrix (D × D) (D × D) Ω)) := by
    exact (show Along ν (1 : Matrix (D × D) (D × D) ℂ)
      (1 : Matrix (D × D) (D × D) Ω) from ⟨1,
        Matrix.map_one _ (_root_.map_zero ν.A.subtype) (_root_.map_one ν.A.subtype),
        Matrix.map_one _ (_root_.map_zero ν.reduce) (_root_.map_one ν.reduce)⟩).smul scalar
  have numerical : f*g = s • (1 : Matrix (D × D) (D × D) Ω) :=
    Images.same_value (eq ▸ (show Along ν (F*G) (f*g) from ⟨H,hSource,hTarget⟩)) transfer
  refine ⟨s,?_,numerical⟩
  intro zero
  apply live
  rw [numerical,zero,zero_smul,Matrix.trace_zero]

theorem not_oneLine_of_identity_density (hf : Along ν F f) (hg : Along ν G g)
    (eq : F * G = c • (1 : Matrix (D × D) (D × D) ℂ))
    (live : (f*g).trace ≠ 0) (dimension : 1 < Fintype.card D) : ¬OneLine f := by
  obtain ⟨s,hs,actual⟩ := identity_density_of_live_trace hf hg eq live
  have rank : 1 < (f*g).rank := by
    rw [actual,Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hs),
      Matrix.rank_one,Fintype.card_prod]
    nlinarith
  intro line
  exact rank.not_ge ((Matrix.rank_mul_le_left _ _).trans line.rank_le)

end Holant.Oracle.Transfer
