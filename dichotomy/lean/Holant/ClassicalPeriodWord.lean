import Holant.ClassicalRouteWidth

/-!
# Cancellation in a supported corner

The identity of a pure return is the projector on its active support.
Cancelling a repeated prefix and suffix therefore only requires
partial inverses. The ambient matrices need not be invertible.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
noncomputable section

namespace Holant.Pauli

namespace Route

variable {M : Type} [Monoid M] {P A B : M}

structure CornerUnit (P A : M) : Prop where
  first : P * A = A
  last : A * P = A
  inverse : ∃ C, C * A = P ∧ A * C = P

namespace CornerUnit

theorem mul (h : CornerUnit P A) (g : CornerUnit P B) : CornerUnit P (A * B) := by
  obtain ⟨C,hc,hc'⟩ := h.inverse
  obtain ⟨D,hd,hd'⟩ := g.inverse
  refine ⟨by rw [← mul_assoc,h.first],by rw [mul_assoc,g.last],D*C,?_,?_⟩
  · rw [← mul_assoc,mul_assoc D,hc,mul_assoc,g.first,hd]
  rw [← mul_assoc,mul_assoc A,hd',h.last,hc']

theorem pow (h : CornerUnit P A) {n : ℕ} (hn : 0 < n) : CornerUnit P (A ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · simpa only [hn,Nat.zero_add,pow_one] using h
    rw [pow_succ]
    exact (ih (by omega)).mul h

theorem cancel_left {X Y : M} (h : CornerUnit P A) (hx : CornerUnit P X)
    (hy : CornerUnit P Y) {n : ℕ} (he : A ^ n * X = A ^ n * Y) : X = Y := by
  by_cases hn : n = 0
  · simpa [hn] using he
  obtain ⟨C,hc,_⟩ := (h.pow (Nat.pos_of_ne_zero hn)).inverse
  have ht := congrArg (C * ·) he
  simpa only [← mul_assoc,hc,hx.first,hy.first] using ht

theorem cancel_right {X Y : M} (h : CornerUnit P A) (hx : CornerUnit P X)
    (hy : CornerUnit P Y) {n : ℕ} (he : X * A ^ n = Y * A ^ n) : X = Y := by
  by_cases hn : n = 0
  · simpa [hn] using he
  obtain ⟨C,_,hc⟩ := (h.pow (Nat.pos_of_ne_zero hn)).inverse
  have ht := congrArg (· * C) he
  simpa only [mul_assoc,hc,hx.last,hy.last] using ht

theorem sandwich {n m : ℕ} (h : CornerUnit P A) (g : CornerUnit P B) (hn : 0 < n ∨ 0 < m) :
    CornerUnit P (A ^ n * B ^ m) := by
  by_cases h₁ : n = 0
  · rw [h₁,pow_zero,one_mul]
    exact g.pow (by omega)
  by_cases h₂ : m = 0
  · rw [h₂,pow_zero,mul_one]
    exact h.pow (by omega)
  exact (h.pow (by omega)).mul (g.pow (by omega))

theorem comparison {n j k : ℕ} (h : CornerUnit P A) (g : CornerUnit P B)
    (hj : j < k) (hk : k ≤ n) (he : A ^ (n-j) * B ^ j = A ^ (n-k) * B ^ k) :
    A ^ (k-j) = B ^ (k-j) := by
  rw [show n-j = n-k + (k-j) by omega,pow_add,mul_assoc,
    show B ^ k = B ^ (k-j) * B ^ j by rw [← pow_add,Nat.sub_add_cancel hj.le]] at he
  have hp : 0 < k-j := Nat.sub_pos_of_lt hj
  have hx := h.sandwich (m := j) g (Or.inl hp)
  have hy := g.sandwich (m := j) g (Or.inl hp)
  exact g.cancel_right (h.pow hp) (g.pow hp) (h.cancel_left hx hy he)

end CornerUnit

end Route

end Holant.Pauli

