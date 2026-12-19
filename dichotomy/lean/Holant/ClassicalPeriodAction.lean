import Holant.ClassicalPeriodCycles

/-!
# Covariance of the reference powers

The same length 2q works for a passage followed by a return in either
order. The induced reference powers intertwine the passage. This is
an identity of the physical maps, including ambient spectators.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D J : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : J → Op X} {A B : Map X X}


theorem exchange_power (u v : Map X X) (k : ℕ) :
    (u * v) ^ k * u = u * (v * u) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ' (v*u),Matrix.mul_assoc,ih,Matrix.mul_assoc,Matrix.mul_assoc]

namespace Cut

variable (L : Cut S U P) {n m q : ℕ} {x y : J} {C₀ : Map X X}

omit [DecidableEq X] in
theorem returns (hq : 0 < q) (hd : L.R (q+q) = L.R q) (g : L.walk 1 x y A) :
    ∃ B, L.walk (2*q-1) y x B :=
  L.powers.close hq hd ⟨_,g⟩

variable [DecidableEq D] [Nonempty D] (H : Physical S)

include H

theorem covariance (hq : 0 < q) (hd : L.R (q+q) = L.R q) (g : L.walk 1 x y A)
    (hx : L.Reference q x B) (hy : L.Reference q y C₀)
    (hm : 0 < m) (hw : Fintype.card X ^ 4 ≤ m) :
    B ^ (m.factorial * (2*q)) * A = A * C₀ ^ (m.factorial * (2*q)) := by
  obtain ⟨V,hv⟩ := L.returns hq hd g
  have ha := L.append g hv
  have hb := L.append hv g
  rw [show 1+(2*q-1) = 2*q by omega] at ha
  rw [show 2*q-1+1 = 2*q by omega] at hb
  rw [← L.period H hq hx (by omega) ha hm hw,← L.period H hq hy (by omega) hb hm hw]
  exact exchange_power _ _ _

theorem transport {C' : J → Map X X} {M : ℕ}
    (hh : ∀ x, L.Reference q x (C' x)) (hq : 0 < q) (hd : L.R (q+q) = L.R q)
    (hm : 0 < m) (hw : Fintype.card X ^ 4 ≤ m) (hk : m.factorial * (2*q) ∣ M) :
    (∀ x y A, L.walk 1 x y A → C' x ^ M * A = A * C' y ^ M) ∧
    (∀ x n A, 0 < n → L.walk n x x A → A ^ (M*q) = C' x ^ (M*n)) := by
  obtain ⟨k,rfl⟩ := hk
  constructor
  · intro x y A ha
    have ht := L.covariance H hq hd ha (hh x) (hh y) hm hw
    rw [pow_mul (C' x) (m.factorial * (2*q)) k,pow_mul (C' y) (m.factorial * (2*q)) k]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ,pow_succ,Matrix.mul_assoc,ht,← Matrix.mul_assoc,ih,Matrix.mul_assoc]
  intro x n A hn ha
  have hu := L.period H hq (hh x) hn ha hm hw
  have ht := congrArg (fun z => z ^ ((2*q)*k)) hu
  simp only [← pow_mul] at ht
  rw [show m.factorial * (2*q) * k * q = m.factorial * q * (2*q*k) by ring,
      show m.factorial * (2*q) * k * n = m.factorial * n * (2*q*k) by ring]
  exact ht

end Cut

end Route

end Holant.Pauli

