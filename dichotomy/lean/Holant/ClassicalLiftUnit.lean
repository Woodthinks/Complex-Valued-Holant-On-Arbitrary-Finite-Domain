import Holant.ClassicalToralParallel

/-!
# The unitary adjoint action of a projective isometry

Dividing by the Gram scalar removes all ambiguity in choosing a pure
factor, including its arbitrary complex phase. The resulting map is
multiplicative along a path of rectangular products.
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section

namespace Holant.Pauli
namespace Slot.Toral

open Matrix Channel Gauge
open scoped MatrixOrder ComplexOrder Kronecker Classical

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
  {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}

def normFactor (A : Matrix X Y ℂ) : ℂ := trace (A * Aᴴ) * (Fintype.card X : ℂ)⁻¹

def adjointAction (A : Matrix X Y ℂ) : Matrix (X × X) (Y × Y) ℂ :=
  (normFactor A)⁻¹ • paired A A

theorem Proportional.id : Proportional (1 : Op X) := ⟨1,one_pos,by simp,by simp⟩

theorem Proportional.mul (h : Proportional M) (g : Proportional N) :
    Proportional (M * N) := by
  obtain ⟨a,ha,h1,h2⟩ := h
  obtain ⟨b,hb,g1,g2⟩ := g
  refine ⟨a*b,mul_pos ha hb,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc N,g1,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,h1,smul_smul,mul_comm]
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Nᴴ,h2,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,g2,smul_smul]

theorem Proportional.adjoint (h : Proportional M) : Proportional Mᴴ := by
  obtain ⟨a,ha,h1,h2⟩ := h
  exact ⟨a,ha,by rw [Matrix.conjTranspose_conjTranspose,h2],by rw [Matrix.conjTranspose_conjTranspose,h1]⟩

omit [DecidableEq Y] in
theorem factor_value [Nonempty X] {c : ℂ} (h : M * Mᴴ = c • 1) : normFactor M = c := by
  have hn : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [normFactor,h,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,mul_assoc,mul_inv_cancel₀ hn,mul_one]

variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
theorem Proportional.factor (h : Proportional M) :
    0 < normFactor M ∧ M * Mᴴ = normFactor M • (1 : Op X) ∧
    Mᴴ * M = normFactor M • (1 : Op Y) := by
  obtain ⟨a,ha,h1,h2⟩ := h
  rw [factor_value h1]
  exact ⟨ha,h1,h2⟩

omit [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] in
theorem factor_scale (M : Matrix X Y ℂ) (c : ℂ) :
    normFactor (c • M) = (c * star c) * normFactor M := by
  rw [normFactor,normFactor,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_smul,smul_eq_mul,mul_assoc]

omit [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y] in
theorem action_scale {c : ℂ} (hc : c ≠ 0) (M : Matrix X Y ℂ) :
    adjointAction (c • M) = adjointAction M := by
  rw [adjointAction,factor_scale,paired,Matrix.conjTranspose_smul,Matrix.transpose_smul,
    Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,smul_smul,_root_.mul_inv_rev,
    mul_assoc _ c (star c),mul_assoc,inv_mul_cancel₀ (mul_ne_zero hc (star_ne_zero.mpr hc)),mul_one]
  rfl

theorem Proportional.action_mul (h : Proportional M) (g : Proportional N) :
    adjointAction (M * N) = adjointAction M * adjointAction N := by
  have e : normFactor (M * N) = normFactor M * normFactor N := by
    apply factor_value
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc N,g.factor.2.1,
      Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,h.factor.2.1,smul_smul,mul_comm]
  rw [adjointAction,e,mul_inv,adjointAction,adjointAction,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,paired_mul]

theorem Proportional.action_star (h : Proportional M) :
    (adjointAction M)ᴴ = adjointAction Mᴴ := by
  rw [adjointAction,Matrix.conjTranspose_smul,paired_star,star_inv₀,(IsSelfAdjoint.of_nonneg h.factor.1.le).star_eq,adjointAction,
    factor_value (show Mᴴ * Mᴴᴴ = normFactor M • (1 : Op Y) by
      rw [Matrix.conjTranspose_conjTranspose,h.factor.2.2])]

theorem action_one : adjointAction (1 : Op X) = 1 := by
  rw [adjointAction,factor_value (c := 1) (by simp),inv_one,one_smul,paired,
    Matrix.conjTranspose_one,Matrix.transpose_one,Matrix.one_kronecker_one]

theorem Proportional.action_unitary (h : Proportional M) :
    adjointAction M * (adjointAction M)ᴴ = 1 ∧ (adjointAction M)ᴴ * adjointAction M = 1 := by
  rw [h.action_star,← h.action_mul h.adjoint,← h.adjoint.action_mul h,h.factor.2.1,h.factor.2.2,
    action_scale h.factor.1.ne',action_scale h.factor.1.ne',action_one,action_one]
  exact ⟨rfl,rfl⟩

end Slot.Toral

end Holant.Pauli

