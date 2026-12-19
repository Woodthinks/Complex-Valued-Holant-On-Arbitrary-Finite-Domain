import Holant.MachineTransitionLaws

/-!
# A common terminal witness in a finite field

The machine checks only whether a partial trace is nonzero. To
certify this test as a classical support we use powers of the
partial trace. A common exponent exists because every nonzero
closed partial trace is invertible on its support. That support has
nonzero trace. The exponent is never used by the machine.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix ClassicalSum.Cycle
open scoped Classical

namespace Route

open Transition

variable {X I K : Type} [Field K] [Fintype X] [DecidableEq X]
  {T P Q M N : Matrix X X K} {A : MapOn X K} {p : Prop}

def Corner (T : Matrix X X K) : Prop :=
  ∃ P B : Matrix X X K, P.trace ≠ 0 ∧ B * T = P ∧ P * T = T

omit [DecidableEq X] in
theorem Corner.scale (h : Corner T) {c : K} (hc : c ≠ 0) : Corner (c • T) := by
  obtain ⟨P,B,hn,he,hp⟩ := h
  refine ⟨P,c⁻¹ • B,hn,?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,inv_mul_cancel₀ hc,one_smul,he]
  rw [Matrix.mul_smul,hp]

omit [DecidableEq X] in
theorem partial_corner (h : Step P P M A p) (ht : partialTrace A ≠ 0) :
    Corner (partialTrace A) := by
  have hn : Pᵀ.trace ≠ 0 := by rw [Matrix.trace_transpose]; exact h.start.unit
  by_cases hp : p
  · obtain ⟨N,e,rfl⟩ := h.pure hp
    rw [C,partial_conjugation]
    refine Corner.scale ?_ ((e.live h.start).mp ht)
    exact ⟨Pᵀ,Mᵀ,hn,by rw [← Matrix.transpose_mul,e.left],by rw [← Matrix.transpose_mul,e.onP']⟩
  rw [h.product hp,partial_Z h.start]
  have e : Pᵀ * Pᵀ = Pᵀ := by rw [← Matrix.transpose_mul,h.start.square]
  exact Corner.scale ⟨Pᵀ,Pᵀ,hn,e,e⟩ (inv_ne_zero h.start.unit)

omit [DecidableEq X] in
theorem partial_mismatch (h : Step P Q M A p) (he : Q * P = 0) :
    partialTrace A = 0 := by
  by_cases hp : p
  · obtain ⟨N,e,rfl⟩ := h.pure hp
    have hz : M.trace = 0 := by
      calc
        M.trace = (P * (M * Q)).trace := by rw [e.onQ',e.onP]
        _ = 0 := by rw [← Matrix.mul_assoc,Matrix.trace_mul_comm,
          ← Matrix.mul_assoc,he,Matrix.zero_mul,Matrix.trace_zero]
    rw [C,partial_conjugation,hz,zero_smul]
  rw [h.product hp]
  ext x y
  simp only [partialTrace,Z,Matrix.of_apply,← Finset.sum_mul,Matrix.zero_apply]
  have e : (∑ i, P i x * Q y i) = 0 := by
    simpa only [Matrix.mul_apply,Matrix.zero_apply,mul_comm] using congrFun (congrFun he y) x
  rw [e,zero_mul]

theorem Corner.period {m n : ℕ} (h : Corner T) (hn : 0 < n)
    (e : T ^ m = T ^ (m+n)) : (T ^ n).trace ≠ 0 := by
  obtain ⟨P,B,hp,hb,ht⟩ := h
  have hu (r : ℕ) : P * T^(r+1) = T^(r+1) := by
    rw [pow_succ',← Matrix.mul_assoc,ht]
  suffices P = T ^ n by rwa [← this]
  induction m with
  | zero =>
    rw [pow_zero,zero_add] at e
    obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [← hu r,← e,Matrix.mul_one]
  | succ k ih =>
    rw [Nat.succ_add,pow_succ',pow_succ' T (k+n)] at e
    have hz := congrArg (B * ·) e
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hb] at hz
    cases k with
    | zero =>
      rw [pow_zero,Matrix.mul_one,zero_add] at hz
      obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rwa [hu r] at hz
    | succ j =>
      rw [Nat.succ_add,hu,hu] at hz
      exact ih (by rw [Nat.succ_add]; exact hz)

theorem common_corner [Finite K] [Fintype I] (F : I → Matrix X X K)
    (h : ∀ i, F i ≠ 0 → Corner (F i)) :
    ∃ m : ℕ, 0 < m ∧ ∀ i, (F i ^ m).trace ≠ 0 ↔ F i ≠ 0 := by
  obtain ⟨a,b,hab,he⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => fun i => F i ^ n) (fun _ => Set.mem_univ _)
  refine ⟨b-a,Nat.sub_pos_of_lt hab,fun i => ⟨?_,?_⟩⟩
  · intro hn hz
    exact hn (by rw [hz,zero_pow (Nat.sub_pos_of_lt hab).ne',Matrix.trace_zero])
  intro hn
  apply Corner.period (m := a) (h i hn) (Nat.sub_pos_of_lt hab)
  rw [Nat.add_sub_of_le hab.le]
  exact congrFun he i

end Route

end Holant.Pauli

