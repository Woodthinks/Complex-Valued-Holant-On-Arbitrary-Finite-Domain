import Holant.ClassicalLiftUnit
import Holant.ClassicalLiftFlow

/-!
# Partial unitaries between embedded matrix sectors
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped Kronecker Classical MatrixOrder ComplexOrder

namespace Slot.Hilbert

open Transition Toral

variable {X A B J K : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype J] [Fintype K]
  [DecidableEq A] [DecidableEq B] [DecidableEq J] [DecidableEq K]
  [Nonempty A] [Nonempty B] [Nonempty J] [Nonempty K]
  {U : Matrix X (A × B) ℂ} {V : Matrix X (J × K) ℂ} {M : Matrix A J ℂ}

def bridge (U : Matrix X (A × B) ℂ) (V : Matrix X (J × K) ℂ) (M : Matrix A J ℂ) :=
  lift U * adjointAction M * (lift V)ᵀ

theorem bridge_pure (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (h : Proportional M) :
    Pure (space U) (space V)ᵀ (bridge U V M) (bridge U V M)ᴴ := by
  have e : (lift V)ᵀ * ((lift V)ᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.transpose_mul,iso hv,
      Matrix.transpose_one]
  have f : (space V)ᵀ = ((lift V)ᵀ)ᴴ * (lift V)ᵀ := by
    rw [space,Matrix.transpose_mul,Matrix.conjTranspose_transpose_eq_transpose_conjTranspose]
  rw [f,bridge]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (lift V)ᵀ ((lift V)ᵀ)ᴴ,e,Matrix.one_mul,
      ← Matrix.mul_assoc (adjointAction M) (adjointAction M)ᴴ,h.action_unitary.1,Matrix.one_mul]
    rfl
  · simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (lift U)ᴴ (lift U),iso hu,Matrix.one_mul,
      ← Matrix.mul_assoc (adjointAction M)ᴴ (adjointAction M),h.action_unitary.2,Matrix.one_mul]
  · simp only [space,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (lift U)ᴴ (lift U),iso hu,Matrix.one_mul]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lift V)ᵀ ((lift V)ᵀ)ᴴ,e,Matrix.one_mul]

theorem bridge_step (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (h : Proportional M) :
    Step (space U) (space V)ᵀ (bridge U V M)
      (C (bridge U V M) (bridge U V M)ᴴ) True := by
  have hq : Support (space V)ᵀ := by
    exact ⟨by rw [← Matrix.transpose_mul,projection hv],
      by rw [Matrix.trace_transpose]; exact (spatial hv).ne'⟩
  exact ⟨legal hu,hq,fun _ => ⟨_,bridge_pure hu hv h,rfl⟩,fun e => (e trivial).elim⟩

theorem erase_step (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) :
    Step (space U) (space V)ᵀ 0 (Z (space U) (space V)ᵀ) False := by
  have hq : Support (space V)ᵀ := by
    exact ⟨by rw [← Matrix.transpose_mul,projection hv],
      by rw [Matrix.trace_transpose]; exact (spatial hv).ne'⟩
  exact ⟨legal hu,hq,fun e => e.elim,fun _ => rfl⟩

omit [Nonempty J] [Fintype X] in
theorem bridge_eq (U : Matrix X (A × B) ℂ) (V : Matrix X (J × K) ℂ)
    (h : Proportional M) :
    ∃ c : ℂ, 0 < c ∧ raw U * paired M M * (raw V)ᵀ = c • bridge U V M := by
  have hc := mul_pos (mul_pos (pos (B := B)) (inv_pos.mpr h.factor.1)) (pos (B := K))
  refine ⟨_,inv_pos.mpr hc,?_⟩
  have eq : bridge U V M =
      (factor B * (normFactor M)⁻¹ * factor K) • (raw U * paired M M * (raw V)ᵀ) := by
    simp only [bridge,lift,adjointAction,Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    congr 1
    ring
  rw [eq,inv_smul_smul₀ hc.ne']

omit [Fintype X] in
theorem shell_scalar (W : Op X) (c : ℂ) :
    shell (c • W) = (c * star c) • shell W := by
  ext ⟨x,y⟩ ⟨z,w⟩
  change c * W x y * star (c * W z w) = c * star c * (W x y * star (W z w))
  rw [star_mul',mul_mul_mul_comm]

omit [Nonempty J] in
theorem unit_formula (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1) (h : Proportional M)
    {F G : Op (X × X)}
    (hf : ((U * Uᴴ) ⊗ₖ (U * Uᴴ)) * F = localSwap U)
    (hg : ((V * Vᴴ) ⊗ₖ (V * Vᴴ)) * G = localSwap V) :
    ∃ z : ℂ, 0 < z ∧ test (expose U V (shell M)) F G =
      z • Route.choiGate (C (bridge U V M) (bridge U V M)ᴴ) := by
  obtain ⟨c,hc,eq⟩ := bridge_eq U V h
  refine ⟨_,Slot.Array.scaled hc.ne',?_⟩
  rw [test_pure hu hv M hf hg,eq,shell_scalar,Route.choi_C]

omit [Nonempty A] in
theorem product_formula (U : Matrix X (A × B) ℂ)
    (hv : Vᴴ * V = 1) {F G : Op (X × X)}
    (hf : ((U * Uᴴ) ⊗ₖ (U * Uᴴ)) * F = localSwap U)
    (hg : ((V * Vᴴ) ⊗ₖ (V * Vᴴ)) * G = localSwap V) :
    ∃ z : ℂ, 0 < z ∧ test (expose U V 1) F G =
      z • Route.choiGate (Z (space U) (space V)ᵀ) := by
  refine ⟨(Fintype.card B : ℂ) * Fintype.card K * (space V).trace,
    mul_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos))
      (spatial hv),?_⟩
  rw [test_mixed U V hf hg,Route.choi_Z,Matrix.trace_transpose,Matrix.transpose_transpose,
    smul_smul,mul_assoc,mul_inv_cancel₀ (spatial hv).ne',mul_one]

end Slot.Hilbert

end Holant.Pauli

