import Holant.ClassicalRouteTraceMultiplier

/-! A periodic matrix-space return whose inverse coefficients represent
slot conjugations yields a physical return on the original alphabet.
The extra exponent is bounded, and every block survives the second
partial trace with its coefficient a nonzero scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Holant.Pauli

open Matrix Holant.Channel Holant.Cook.Directed
open scoped Classical MatrixOrder ComplexOrder Kronecker

namespace Slot.Toral

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X] {M : Op X}

omit [Nonempty X] in
theorem Proportional.pow (h : Proportional M) (n : ℕ) : Proportional (M ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Proportional.id
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Proportional.action_pow (h : Proportional M) (n : ℕ) :
    adjointAction (M ^ n) = (adjointAction M) ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,Slot.Toral.action_one]
  | succ n ih => rw [pow_succ,pow_succ,(h.pow n).action_mul h,ih]

omit [Nonempty X] [DecidableEq X] in
theorem trace_adjointAction (M : Op X) :
    (adjointAction M).trace = (normFactor M)⁻¹ * (M.trace * star M.trace) := by
  rw [adjointAction,Matrix.trace_smul,paired,Matrix.trace_kronecker,
    Matrix.trace_transpose,Matrix.trace_conjTranspose,smul_eq_mul]

end Slot.Toral

namespace Route.Periodic

open Slot.Hilbert Slot.Toral Conditional

variable {C D X J : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} {U : Placement C D X}
  {P : J → Op (X × X)} {r : J → J → Map (X × X) (X × X) → Prop} {m : ℕ}
  (W : Periodic S (Physical.matrices U) P r m)
  {A B : J → Type} [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)] [∀ j, DecidableEq (A j)]
  [∀ j, Fintype (B j)] [∀ j, Nonempty (B j)] [∀ j, DecidableEq (B j)]

theorem ordinary (H : Pauli.Physical S) (hm : 0 < m) (hP : Sectors P)
    (V : ∀ j, Matrix X (A j × B j) ℂ) (M : ∀ j, Op (A j))
    (hi : ∀ j, (V j)ᴴ * V j = 1) (hM : ∀ j, Proportional (M j))
    (hc : ∀ j, ∃ c : ℂ,c ≠ 0 ∧
      (W.block j).inverse = c • expand (lift (V j)) (adjointAction (M j))) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card (X × X) ^ Fintype.card J ∧
      ∃ z : J → ℂ, (∀ j, z j ≠ 0) ∧
      U.Allows S (∑ j, z j • Slot.action (V j) (M j ^ (W.power * n))) := by
  obtain ⟨n,hn,hb,ht,hg⟩ := W.traceMultiplier H hm hP
  choose c hcn he using hc
  let s := W.power * n
  let q := fun j => M j ^ s
  let a := fun j => W.z j ^ n * c j ^ s
  have hpositive : 0 < s := Nat.mul_pos (W.positive hm) hn
  have ep (j : J) : (W.block j).inverse ^ s =
      c j ^ s • expand (lift (V j)) (adjointAction (q j)) := by
    obtain ⟨k,ek⟩ := Nat.exists_eq_succ_of_ne_zero hpositive.ne'
    rw [he,smul_pow,show adjointAction (q j) = (adjointAction (M j)) ^ s from
      (hM j).action_pow s, ek,expand_pow (iso (hi j))]
  have et (j : J) : (q j).trace ≠ 0 := by
    have e := ht j
    change ((W.block j).inverse ^ s).trace ≠ 0 at e
    rw [ep,Matrix.trace_smul,expand_trace (iso (hi j)),trace_adjointAction] at e
    exact left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul e))
  have hgate : (Physical.matrices U).Allows S
      (∑ j, a j • expand (lift (V j)) (adjointAction (q j))) := by
    change (Physical.matrices U).Allows S (∑ j, W.z j ^ n • (W.block j).inverse ^ s) at hg
    simpa only [ep,smul_smul,a] using hg
  let weight := fun j => factor (B j) * factor (B j) * (normFactor (q j))⁻¹ * star (q j).trace
  refine ⟨n,hn,hb,fun j => a j * weight j,fun j => ?_,ordinary_return U V q a hi hgate⟩
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (W.live j)) (pow_ne_zero _ (hcn j)))
    (mul_ne_zero ?_ (star_ne_zero.mpr (et j)))
  exact mul_ne_zero (mul_ne_zero (Slot.Hilbert.pos (B := B j)).ne' (Slot.Hilbert.pos (B := B j)).ne')
    (inv_ne_zero (((hM j).pow s).factor.1.ne'))

end Route.Periodic
end Holant.Pauli
