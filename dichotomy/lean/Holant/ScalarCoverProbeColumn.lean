import Holant.ScalarCoverProbeLift
import Holant.ScalarCoverProbeOuter
import Holant.MachineTerminalFramedGrid

/-! A nonzero column in a measured matrix line yields a lift of the
underlying action. The diagonal pivot used to split the integral
line can be different from the column selected by the reader. -/
set_option autoImplicit false
set_option maxHeartbeats 310000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Oracle.Chart.Transfer JointFrame Quadratic Descent Channel Channel.Filtration Pauli
open scoped Classical

variable {K L D : Type} [Field K] [Field L] [Fintype D] [DecidableEq D]
  {ν : Place L} {φ : K →+* L} {a : ChartFrame D D L}

omit [DecidableEq D] in
theorem probeColumn_trace (A : Channel.Op D) (s : ℂ)
    (idem : (s • Channel.outer A) * (s • Channel.outer A) = s • Channel.outer A)
    (nonzero : s • Channel.outer A ≠ 0) :
    trace (s • Channel.outer A) = 1 := by
  let T := s • Channel.outer A
  have mul : trace T • T = T * T := by
    ext i j
    rw [Matrix.mul_apply,Matrix.smul_apply,Matrix.trace,smul_eq_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [T,Matrix.diag_apply,Matrix.smul_apply,Channel.outer,Matrix.vecMulVec_apply,smul_eq_mul]
    ac_rfl
  exact smul_left_injective ℂ nonzero ((mul.trans idem).trans (one_smul ℂ _).symm)

theorem probeColumn_trace_change {R : Type} [Field R] (u : ReplayOp.View R D)
    (A : Matrix (D × D) (D × D) R) :
    trace (Controlled.conj (u.pair u.dual).g A) = trace A := by
  exact (u.pair u.dual).trace A

theorem ProbeLift.of_column {A : Channel.Op D} {Q : Relay.Label D K}
    (w : ν.Aˣ) (mass : trace (ν.A.subtype w.val • Channel.outer A) = 1)
    (h : a.HoldsMatrixSector ν φ (ν.A.subtype w.val • Channel.outer A) Q)
    (z : D × D) (nz : probeColumn Q z ≠ 0) :
    ProbeLift ν φ a A (probeColumn Q z) := by
  obtain ⟨T,⟨O,eq,rfl⟩,measure⟩ := h
  have norm : trace O = 1 := by
    apply ν.A.subtype_injective
    have tr : ν.A.subtype (trace O) = trace (O.map ν.A.subtype) := by
      rw [Matrix.trace,map_sum]
      rfl
    rw [tr,eq,probeColumn_trace_change,mass,map_one]
  let U := a.source.g.val
  let V := a.source.g.inv
  have outer : O.map ν.A.subtype =
      ν.A.subtype w.val • pairedOuter (Controlled.conj a.source.g A)
        (Controlled.conj a.source.g Aᴴ)ᵀ := by
    rw [eq]
    change stack U V * (ν.A.subtype w.val • pairedOuter A Aᴴᵀ) * stack V U = _
    rw [Matrix.mul_smul,Matrix.smul_mul,pairedOuter_stack]
    change _ = ν.A.subtype w.val • pairedOuter (U * A * V) (U * Aᴴ * V)ᵀ
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc Vᵀ]
  obtain ⟨P,R,c,hp,hr,proj⟩ := probeOuter_split O _ _ w outer norm
  have formula : Q.map φ =
      ν.reduce w.val • pairedOuter (a.numeric.push (P.map ν.reduce))
        (a.numeric.push (R.map ν.reduce))ᵀ := by
    rw [measure,proj,probeOuter_map]
    let u := a.numeric.u
    let v := a.numeric.v
    change stack u v * _ * stack v u = _
    rw [Matrix.mul_smul,Matrix.smul_mul,pairedOuter_stack]
    unfold BasisMap.push
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.mul_assoc vᵀ]
  let r := ν.reduce w.val * (a.numeric.push (R.map ν.reduce))ᵀ z.1 z.2
  have read : (probeColumn Q z).map φ = r • a.numeric.push (P.map ν.reduce) := by
    rw [probeColumn_map,formula,probeColumn_paired]
  have live : r ≠ 0 := by
    intro zero
    apply nz
    rw [zero,zero_smul] at read
    exact Matrix.ext fun i j => φ.injective ((congrArg (fun B : Matrix D D L => B i j) read).trans
      (map_zero φ).symm)
  exact ⟨P,R,c,Units.mk0 _ live,hp,hr,read⟩

end Holant.Oracle.Chart.Weyl
