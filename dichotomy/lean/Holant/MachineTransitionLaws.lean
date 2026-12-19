import Holant.MachineTransition

/-!
# Multiplication and terminal tests

One product step changes the entire transfer to a normalized trace.
On a pure route the coefficient matrices multiply in the direction of
the traversal. A single partial trace detects the ordinary ket trace,
even when the trace of the inverse vanishes.
-/

set_option autoImplicit false
namespace Holant.ClassicalSum.Cycle.Transition
open Matrix

variable {X K : Type} [Field K] [Fintype X]
variable {P Q R M N A B : Matrix X X K}

namespace Pure

theorem onP' (h : Pure P Q M N) : N * P = N := by
  rw [← h.right,← Matrix.mul_assoc,h.left,h.onQ]

theorem onQ' (h : Pure P Q M N) : M * Q = M := by
  rw [← h.left,← Matrix.mul_assoc,h.right,h.onP]

theorem comp (h : Pure P Q M N) (k : Pure Q R A B) : Pure P R (M*A) (B*N) where
  right := by rw [← Matrix.mul_assoc,Matrix.mul_assoc M A B,k.right,h.onQ',h.right]
  left := by rw [← Matrix.mul_assoc,Matrix.mul_assoc B N M,h.left,k.onP',k.left]
  onP := by rw [← Matrix.mul_assoc,h.onP]
  onQ := by rw [← Matrix.mul_assoc,k.onQ]

theorem live (h : Pure P Q M N) (p : Support P) :
    partialTrace (C M N) ≠ 0 ↔ M.trace ≠ 0 := by
  have a : N ≠ 0 := fun e => p.unit (by rw [← h.right,e,Matrix.mul_zero,trace_zero])
  rw [C,partial_conjugation]
  exact ⟨fun t e => t (by rw [e,zero_smul]),fun e => smul_ne_zero e (by simpa using a)⟩

end Pure

theorem partial_Z (h : Support P) : partialTrace (Z P P) = P.trace⁻¹ • Pᵀ := by
  ext j k
  simp only [partialTrace,Z,of_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,
    ← Finset.sum_mul,trace,diag_apply]
  rw [show ∑ i, P i j * P k i = (P * P) k j from by
    simp only [mul_apply,mul_comm],h.square]
  ring

theorem Support.live (h : Support P) : partialTrace (Z P P) ≠ 0 := by
  rw [partial_Z h]
  have a : P ≠ 0 := fun e => h.unit (by rw [e,trace_zero])
  exact smul_ne_zero (inv_ne_zero h.unit) (by simpa using a)

structure Step (P Q M : Matrix X X K) (A : MapOn X K) (p : Prop) : Prop where
  start : Support P
  finish : Support Q
  pure : p → ∃ N, Pure P Q M N ∧ A = C M N
  product : ¬p → A = Z P Q

namespace Step
variable {S T : MapOn X K} {p q : Prop}

theorem comp (h : Step P Q M S p) (k : Step Q R A T q) :
    Step P R (M*A) (S*T) (p ∧ q) := by
  refine ⟨h.start,k.finish,?_,?_⟩
  · rintro ⟨u,v⟩
    obtain ⟨N,a,rfl⟩ := h.pure u
    obtain ⟨B,b,rfl⟩ := k.pure v
    exact ⟨B*N,a.comp b,C_mul_C _ _ _ _⟩
  · intro e
    by_cases u : p
    · obtain ⟨N,a,rfl⟩ := h.pure u
      rw [k.product (fun r => e ⟨u,r⟩),C_mul_Z P Q R _ _ a h.start]
    · rw [h.product u]
      by_cases v : q
      · obtain ⟨B,b,rfl⟩ := k.pure v
        exact Z_mul_C P Q R _ _ b k.finish
      · rw [k.product v,Z_mul_Z P Q R h.finish]

theorem anchor (h : Step P Q M S p) : Y P * S = S := by
  by_cases a : p
  · obtain ⟨N,t,rfl⟩ := h.pure a
    rw [Y,C_mul_C,t.onP,t.onP']
  · have e := h.start.square
    rw [h.product a]
    exact C_mul_Z P P Q P P ⟨e,e,e,e⟩ h.start

theorem terminal (h : Step P P M S p) :
    partialTrace S ≠ 0 ↔ (p → M.trace ≠ 0) := by
  by_cases a : p
  · obtain ⟨N,e,rfl⟩ := h.pure a
    simpa only [a,true_implies] using e.live h.start
  · rw [h.product a]
    exact iff_of_true h.start.live (fun v => False.elim (a v))

end Step
end Holant.ClassicalSum.Cycle.Transition
