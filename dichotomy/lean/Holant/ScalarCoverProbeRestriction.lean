import Holant.ScalarCoverProbeSupport
import Holant.ScalarCoverProbeIntegral
import Holant.ChannelFlagLiftUnit

/-! Restricting a measured action to an occupied book word. The
same restriction is used after reduction, including at repeated
incidences of the input graph. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Channel Channel.Filtration.Controlled Descent
open scoped Classical

variable {L D A B : Type} [Field L] [Fintype D] [DecidableEq D] [Fintype A]
  [DecidableEq A] [Fintype B] (ν : Place L) (e : A ↪ D)

omit [Fintype D] [DecidableEq A] in
theorem probe_gauge (P : Matrix D B ℂ) (C : Matrix B A ℂ) (X : Channel.Op A)
    (c : ℂ) (normal : star c * c = 1) (frame : P * C = c • inc ℂ e) :
    P * (C * X * Cᴴ) * Pᴴ = inc ℂ e * X * (inc ℂ e)ᵀ := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc (C * X),← Matrix.conjTranspose_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    frame,Matrix.conjTranspose_smul,inc_star,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm c,normal,one_smul]

theorem probe_submatrix (S : Matrix D D ν.A) (T : Channel.Op A)
    (lift : S.map ν.A.subtype = inc ℂ e * T * (inc ℂ e)ᵀ) :
    (S.submatrix e e).map ν.A.subtype = T ∧
      S.map ν.reduce * inc L e = inc L e * (S.submatrix e e).map ν.reduce := by
  have sub : (S.submatrix e e).map ν.A.subtype = T := by
    have r := congrArg (fun M => (inc ℂ e)ᵀ * M * inc ℂ e) lift
    rw [← Matrix.mul_assoc (inc ℂ e)ᵀ,← Matrix.mul_assoc (inc ℂ e)ᵀ,inc_left,
      Matrix.one_mul,Matrix.mul_assoc T,inc_left,Matrix.mul_one] at r
    refine Eq.trans ?_ r
    ext i j
    rw [mul_inc,inc_mul]
    rfl
  refine ⟨sub,?_⟩
  ext i j
  rw [mul_inc]
  by_cases active : i ∈ Set.range e
  · obtain ⟨i,rfl⟩ := active
    rw [inc_at]
    rfl
  · have zero : S i (e j) = 0 := by
      apply ν.A.subtype_injective
      change S.map ν.A.subtype i (e j) = _
      rw [lift,Matrix.mul_assoc,inc_out e _ i active,map_zero]
    rw [inc_out e _ i active,Matrix.map_apply,zero,map_zero]

theorem probe_restriction (S : Matrix D D ν.A) (T : Channel.Op A)
    (lift : S.map ν.A.subtype = inc ℂ e * T * (inc ℂ e)ᵀ) (f : D → L) :
    let P := inc L e * (inc L e)ᵀ
    ProbeRay (P *ᵥ f) (S.map ν.reduce *ᵥ (P *ᵥ f)) ↔
      ProbeRay (f ∘ e) ((S.submatrix e e).map ν.reduce *ᵥ (f ∘ e)) := by
  dsimp only
  rw [Matrix.mulVec_mulVec,← Matrix.mul_assoc,(probe_submatrix ν e S T lift).2]
  exact ProbeRay.embedded e _ f

theorem probe_reciprocal (S R : Matrix D D ν.A) (T : Channel.Op A) (c : ℂˣ)
    (iso : Tᴴ * T = 1)
    (forward : S.map ν.A.subtype = c.val • (inc ℂ e * T * (inc ℂ e)ᵀ))
    (back : R.map ν.A.subtype = c.inv • (inc ℂ e * Tᴴ * (inc ℂ e)ᵀ)) :
    (R.submatrix e e) * (S.submatrix e e) = 1 ∧
      (S.submatrix e e).map ν.A.subtype = c.val • T := by
  rw [← Matrix.smul_mul,← Matrix.mul_smul] at forward back
  have hv := (probe_submatrix ν e S _ forward).1
  have hw := (probe_submatrix ν e R _ back).1
  refine ⟨?_,hv⟩
  have same : ((R.submatrix e e) * (S.submatrix e e)).map ν.A.subtype =
      (1 : Matrix A A ν.A).map ν.A.subtype := by
    rw [Matrix.map_mul,hv,hw,Matrix.smul_mul,Matrix.mul_smul,smul_smul,c.inv_val,
      one_smul,iso]
    exact Matrix.ext fun i j => by by_cases h : i = j <;> simp [Matrix.one_apply,h]
  exact Matrix.ext fun i j => ν.A.subtype_injective
    (congrArg (fun M : Channel.Op A => M i j) same)

end Holant.Oracle.Chart.Weyl
