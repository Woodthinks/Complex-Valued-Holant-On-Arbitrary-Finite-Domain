import Framework.Isometry
import Mathlib.Tactic.Module

/-! Normalizing a projective involution. The bilinear adjoint in
equality coordinates is ordinary transpose. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace Holant.Framework.Involution
open Matrix
variable {D : Type} [Fintype D] [DecidableEq D]

def plus (J : Matrix D D ℂ) := (2:ℂ)⁻¹ • (1+J)
def minus (J : Matrix D D ℂ) := (2:ℂ)⁻¹ • (1-J)

structure Split (J P Q : Matrix D D ℂ) : Prop where
  unit : P+Q=1
  form : P-Q=J
  left : P*P=P
  right : Q*Q=Q
  orth : P*Q=0
  other : Q*P=0

theorem split {J : Matrix D D ℂ} (e : J*J=1) : Split J (plus J) (minus J) := by
  constructor <;> simp only [plus, minus, Matrix.smul_mul, Matrix.mul_smul, add_mul, sub_mul,
    mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one, e] <;> module

theorem normalize {A : Matrix D D ℂ} (c : ℂ) (hc : c ≠ 0) (sq : A*A=c • 1)
    (ht : ∃ t : ℂ, Aᵀ = t • A) :
    ∃ u : ℂ, u ≠ 0 ∧ (u • A)*(u • A) = 1 ∧
      ((u • A)ᵀ = u • A ∨ (u • A)ᵀ = -(u • A)) := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (show 0 < 2 by decide)
  have eu : u ≠ 0 := fun hz => inv_ne_zero hc (hu.symm.trans (by rw [hz]; norm_num))
  have two : (u • A)*(u • A) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul,sq,smul_smul,← pow_two u,hu,inv_smul_smul₀ hc]
  refine ⟨u,eu,two,?_⟩
  obtain ⟨t,ht⟩ := ht
  by_cases ha : A = 0
  · left; simp [ha]
  have ht' : t^2 = 1 := by
    have hh := congrArg Matrix.transpose ht
    rw [transpose_transpose,transpose_smul,ht,smul_smul] at hh
    exact smul_left_injective ℂ ha (by simpa only [pow_two,one_smul] using hh.symm)
  rw [transpose_smul,ht]
  rcases sq_eq_one_iff.mp ht' with rfl|rfl
  · left; simp
  · right; simp

namespace Split
variable {J P Q : Matrix D D ℂ} (h : Split J P Q)
include h

theorem dimensions : P.rank + Q.rank = Fintype.card D := by
  have t := congrArg Matrix.trace h.unit
  rw [trace_add,Oracle.Chart.idempotent_trace _ h.left,Oracle.Chart.idempotent_trace _ h.right,
    trace_one] at t
  exact_mod_cast t

theorem action : J * P = P ∧ J * Q = -Q := by
  rw [← h.form,sub_mul,h.left,h.other,sub_zero,sub_mul,h.orth,h.right,zero_sub]
  exact ⟨rfl,rfl⟩

theorem nontrivial (ne : J ≠ 1) (neg : J ≠ -1) : 0 < P.rank ∧ 0 < Q.rank := by
  constructor
  · by_contra! z
    have ez : P = 0 := idempotent_of_trace_zero h.left (by
      rw [Oracle.Chart.idempotent_trace _ h.left,Nat.eq_zero_of_le_zero z,Nat.cast_zero])
    have eq := h.unit
    rw [ez,zero_add] at eq
    exact neg (by rw [← h.form,ez,eq,zero_sub])
  · by_contra! z
    have ez : Q = 0 := idempotent_of_trace_zero h.right (by
      rw [Oracle.Chart.idempotent_trace _ h.right,Nat.eq_zero_of_le_zero z,Nat.cast_zero])
    have eq := h.unit
    rw [ez,add_zero] at eq
    exact ne (by rw [← h.form,ez,eq,sub_zero])

end Split

end Holant.Framework.Involution
