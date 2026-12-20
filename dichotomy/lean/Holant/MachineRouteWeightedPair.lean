import Holant.MachineRouteProjectiveInvertible

/-! Unit factors at the two physical slots preserve the reciprocal
matrix required by a native pure transition. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace Holant.Oracle.Chart.Transfer
open Matrix
open scoped Classical

variable {A B K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Field K]
  (F : Matrix A B K) (Q : Matrix B A K)
  (pair : F * Q = 1 ∧ Q * F = 1)
  (u : A → Kˣ) (v : B → Kˣ) (c : Kˣ)

def slotWeightedPair : Matrix A B K := fun a b =>
  (c : K) * (u a : K) * F a b * (v b : K)

theorem slotWeightedPair_diagonal :
    slotWeightedPair F u v c = (c : K) •
      (Matrix.diagonal (fun a => (u a : K)) * F * Matrix.diagonal (fun b => (v b : K))) := by
  ext a b
  simp [slotWeightedPair,Matrix.mul_apply,Matrix.diagonal_apply,mul_assoc]

include pair in
theorem slotWeightedPair_inverse :
    ∃ R : Matrix B A K,slotWeightedPair F u v c * R = 1 ∧
      R * slotWeightedPair F u v c = 1 := by
  let L : Matrix A A K := Matrix.diagonal (fun a => (u a : K))
  let L' : Matrix A A K := Matrix.diagonal (fun a => (((u a)⁻¹ : Kˣ) : K))
  let R : Matrix B B K := Matrix.diagonal (fun b => (v b : K))
  let R' : Matrix B B K := Matrix.diagonal (fun b => (((v b)⁻¹ : Kˣ) : K))
  have ll : L * L' = 1 := by ext a b; by_cases h : a = b <;> simp [L,L',h,Matrix.one_apply]
  have ll' : L' * L = 1 := by ext a b; by_cases h : a = b <;> simp [L,L',h,Matrix.one_apply]
  have rr : R * R' = 1 := by ext a b; by_cases h : a = b <;> simp [R,R',h,Matrix.one_apply]
  have rr' : R' * R = 1 := by ext a b; by_cases h : a = b <;> simp [R,R',h,Matrix.one_apply]
  have value : slotWeightedPair F u v c = (c : K) • (L * F * R) := by
    ext a b
    simp [slotWeightedPair,L,R,Matrix.mul_apply,Matrix.diagonal_apply,mul_assoc]
  refine ⟨((c⁻¹ : Kˣ) : K) • (R' * Q * L'),?_ ,?_⟩
  · rw [value,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc R R',rr,Matrix.one_mul,← Matrix.mul_assoc F Q,pair.1,
      Matrix.one_mul,ll,show (c : K) * (((c⁻¹ : Kˣ) : K)) = 1 by simp,one_smul]
  · rw [value,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc L' L,ll',Matrix.one_mul,← Matrix.mul_assoc Q F,pair.2,
      Matrix.one_mul,rr',show (((c⁻¹ : Kˣ) : K)) * (c : K) = 1 by simp,one_smul]

end Holant.Oracle.Chart.Transfer
