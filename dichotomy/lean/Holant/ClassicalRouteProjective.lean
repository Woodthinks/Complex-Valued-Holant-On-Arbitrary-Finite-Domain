import Holant.ClassicalRouteReference
import Holant.ClassicalRouteReadPeriodic

/-! Equality of two embedded pure rows determines the original slot
coefficient up to a nonzero scalar. Positive powers of a loop can be read
before or after embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Holant.Channel Holant.Cook.Directed
open Holant.Pauli.Route Holant.ClassicalSum.Cycle.Transition
open Slot.Toral Slot.Hilbert
open scoped Classical ComplexOrder Kronecker

namespace Slot.Toral

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {M T : Op X}

omit [DecidableEq X] [Nonempty X] in
theorem adjointAction_as_conjugation (M : Op X) :
    adjointAction M = C ((normFactor M)⁻¹ • M) Mᴴ := by
  ext i j
  simp only [adjointAction,paired,Matrix.smul_apply,Matrix.kroneckerMap_apply,
    Matrix.transpose_apply,ClassicalSum.Cycle.conjugation,Matrix.of_apply,smul_eq_mul,mul_assoc]

private theorem Proportional.nonzero (h : Proportional M) : M ≠ 0 := by
  intro e
  have hf := h.factor.1
  rw [normFactor,e,Matrix.zero_mul,Matrix.trace_zero,zero_mul] at hf
  exact lt_irrefl _ hf

theorem projective_of_action_smul (hM : Proportional M)
    {c : ℂ} (hc : c ≠ 0) (e : adjointAction T = c • adjointAction M) :
    ∃ d : ℂ,d ≠ 0 ∧ T = d • M := by
  rw [adjointAction_as_conjugation,adjointAction_as_conjugation] at e
  have hC : C ((c * (normFactor M)⁻¹) • M) Mᴴ = C ((normFactor T)⁻¹ • T) Tᴴ := by
    refine Eq.trans ?_ e.symm
    ext i j
    simp only [ClassicalSum.Cycle.conjugation,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have hL : (c * (normFactor M)⁻¹) • M ≠ 0 :=
    smul_ne_zero (mul_ne_zero hc (inv_ne_zero hM.factor.1.ne')) hM.nonzero
  obtain ⟨d,hd,he⟩ := conjugation_inverse_smul hL (fun h => hM.nonzero (Matrix.conjTranspose_eq_zero.mp h)) hC
  refine ⟨star d,star_ne_zero.mpr hd,?_⟩
  simpa only [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul] using congrArg Matrix.conjTranspose he

end Slot.Toral

namespace Sites.Selection

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {W : N.Selection} {x : W.Point} {M T : Op (SpaceAt x)}

theorem liftMap_pow (hM : Proportional M) {n : ℕ} (hn : 0 < n) :
    (W.liftMap M) ^ n = W.liftMap (M ^ n) := by
  have he : W.embedded (M ^ n) = (W.embedded M) ^ n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [embedded_loop,embedded_loop,hM.action_pow,expand_pow (W.pointLift_iso x)]
  rw [liftMap,liftMap,Choice.conjugation_power _ _ hn,he,Matrix.conjTranspose_pow]

omit [DecidableEq D] in
theorem liftMap_projective (hM : Proportional M)
    (e : W.liftMap M = W.liftMap T) : ∃ c : ℂ,c ≠ 0 ∧ T = c • M := by
  let F := W.embedded (x := x) (y := x) M
  let B := W.embedded (x := x) (y := x) T
  have hp : Pure (W.pointSpace x) (W.pointSpace x) F Fᴴ := W.embedded_pure (x := x) (y := x) hM
  have hF : F ≠ 0 := by
    intro hz
    have hr := hp.right
    rw [hz,Matrix.zero_mul] at hr
    exact (point_support x).unit (by rw [← hr,Matrix.trace_zero])
  have hc : ClassicalSum.Cycle.Transition.C F Fᴴ = ClassicalSum.Cycle.Transition.C B Bᴴ := e
  obtain ⟨s,hs,h⟩ := conjugation_inverse_smul hF (fun h => hF (Matrix.conjTranspose_eq_zero.mp h)) hc
  have hh : B = star s • F := by
    simpa only [Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_smul] using congrArg Matrix.conjTranspose h
  change expand (W.pointLift x) (adjointAction T) = star s • expand (W.pointLift x) (adjointAction M) at hh
  have hq := congrArg (expand (W.pointLift x)ᴴ) hh
  simp only [expand_scalar,expand_pull (W.pointLift_iso x)] at hq
  exact projective_of_action_smul hM (star_ne_zero.mpr hs) hq

end Sites.Selection
end Holant.Pauli
