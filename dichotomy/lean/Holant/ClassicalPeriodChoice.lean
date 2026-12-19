import Holant.ClassicalPeriodTraces
import Holant.ClassicalPeriodMatching

/-!
# Coherent representatives for returning blocks

A trace channel is represented by the identity on its support.
For all conjugation channels the same positive multiplier gives
an invertible weighted coefficient after partial trace.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X J : Type} [Fintype X] [DecidableEq X] {P M N : Op X} {A : Map X X}

structure Choice (P : Op X) (A : Map X X) where
  forward : Op X
  inverse : Op X
  anchor : Support P
  pure : Pure P P forward inverse
  law : A = C forward inverse ∨ (A = Z P P ∧ forward = P ∧ inverse = P)

namespace Choice

omit [DecidableEq X] in
theorem exists_of_step {p : Prop} (h : Step P P M A p) : Nonempty (Choice P A) := by
  by_cases hp : p
  · obtain ⟨N,hn,e⟩ := h.pure hp
    exact ⟨⟨M,N,h.start,hn,Or.inl e⟩⟩
  have h₀ := h.start.square
  exact ⟨⟨P,P,h.start,⟨h₀,h₀,h₀,h₀⟩,Or.inr ⟨h.product hp,rfl,rfl⟩⟩⟩

theorem pure_power (h : Pure P P M N) {n : ℕ} (hn : 0 < n) :
    Pure P P (M ^ n) (N ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hu : n = 0
    · subst n; simpa using h
    rw [pow_succ,pow_succ' N]
    exact (ih (by omega)).comp h

theorem conjugation_power (M N : Op X) {n : ℕ} (hn : 0 < n) :
    (C M N) ^ n = C (M ^ n) (N ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hu : n = 0
    · subst n; simp
    rw [pow_succ,ih (by omega),C_mul_C,pow_succ M,pow_succ' N]

theorem product_power {P : Op X} (hp : Support P) {n : ℕ} (hn : 0 < n) :
    (Z P P) ^ n = Z P P := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hu : n = 0
    · subst n; simp
    rw [pow_succ,ih (by omega),Z_mul_Z _ _ _ hp]

theorem block_power (hp : Support P) {n : ℕ} (hn : 0 < n) : P ^ n = P := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hu : n = 0
    · subst n; simp
    rw [pow_succ,ih (by omega),hp.square]

theorem coefficient (c : Choice P A) {n : ℕ} (hn : 0 < n)
    (ht : (c.forward ^ n).trace ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ (partialTrace (A ^ n))ᵀ = z • (c.inverse ^ n) := by
  rcases c.law with h|⟨h,_,he⟩
  · refine ⟨_,ht,?_⟩
    refine (congrArg (fun W : Map X X => (partialTrace (W ^ n))ᵀ) h).trans ?_
    rw [conjugation_power _ _ hn,C,partial_conjugation,Matrix.transpose_smul,
      Matrix.transpose_transpose]
  refine ⟨_,inv_ne_zero c.anchor.unit,?_⟩
  refine (congrArg (fun W : Map X X => (partialTrace (W ^ n))ᵀ) h).trans ?_
  rw [product_power c.anchor hn,partial_Z c.anchor,Matrix.transpose_smul,
    Matrix.transpose_transpose,he,block_power c.anchor hn]

variable [Fintype J] [DecidableEq J]

theorem common {T : J → Op X} {R : J → Map X X} (c : ∀ x, Choice (T x) (R x))
    {m : ℕ} (hm : 0 < m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ Fintype.card X ^ Fintype.card J ∧
      ∀ x, ∃ z : ℂ, z ≠ 0 ∧ (partialTrace (R x ^ (m*k)))ᵀ = z • ((c x).inverse ^ (m*k)) := by
  obtain ⟨k,hk,hb,ht⟩ := simultaneous T _ _ (fun x => (c x).anchor)
    (fun x => pure_power (c x).pure hm)
  exact ⟨k,hk,hb,fun x => (c x).coefficient (Nat.mul_pos hm hk) (by rw [pow_mul]; exact ht x)⟩

end Choice

end Route

end Holant.Pauli

