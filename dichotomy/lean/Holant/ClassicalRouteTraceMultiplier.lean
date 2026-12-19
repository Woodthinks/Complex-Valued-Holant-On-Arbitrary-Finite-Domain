import Holant.ClassicalPeriodEstimate
import Holant.ClassicalRouteOrdinaryReturn

/-! A further bounded power of a physical periodic return can be chosen
so that every inverse coefficient has nonzero trace. Powers are taken
on the single allowed gate and preserve its individual blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Route

open Matrix Holant.Channel Holant.Cook.Directed Conditional
open Holant.ClassicalSum.Cycle.Transition
open scoped Classical

variable {X I : Type} [Fintype X] [DecidableEq X] [Fintype I]
  {P A : I → Op X} {z : I → ℂ}

theorem block_sum_pow (h : Sectors P) (hl : ∀ i, P i * A i = A i)
    (hr : ∀ i, A i * P i = A i) {n : ℕ} (hn : 0 < n) :
    (∑ i, z i • A i) ^ n = ∑ i, (z i ^ n) • (A i ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 0
    · subst n
      simp
    have hp : 0 < n := Nat.pos_of_ne_zero he
    rw [pow_succ',ih hp,Matrix.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [Matrix.mul_smul,smul_smul,pow_succ' (z i),pow_succ' (A i)]
    · intro j _ hij
      have hj : P j * A j ^ n = A j ^ n := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
        rw [pow_succ',← Matrix.mul_assoc,hl]
      calc
        _ = A i * (P i * P j) * ((z j ^ n) • (A j ^ n)) := by
          rw [← Matrix.mul_assoc,hr,Matrix.mul_assoc,Matrix.mul_smul (P j),hj]
        _ = 0 := by rw [h.orth _ _ hij.symm,Matrix.mul_zero,Matrix.zero_mul]

namespace Periodic

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty D] [DecidableEq I] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  {U : Placement C D X} {r : I → I → Map X X → Prop} {scale : ℕ}
  (W : Periodic S U P r scale)

omit [DecidableEq D] [Nonempty D] [DecidableEq I] in
theorem inverse_power (hs : 0 < scale) (i : I) :
    Pure (P i) (P i) ((W.block i).inverse ^ W.power) ((W.block i).forward ^ W.power) := by
  apply Choice.pure_power _ (W.positive hs)
  exact ⟨(W.block i).pure.left,(W.block i).pure.right,
    (W.block i).pure.onQ,(W.block i).pure.onP⟩

omit [DecidableEq D] [Nonempty D] [DecidableEq I] in
theorem direct_pow (hs : 0 < scale) (h : Sectors P) {n : ℕ} (hn : 0 < n) :
    W.direct ^ n = ∑ i, (W.z i ^ n) • ((W.block i).inverse ^ (W.power * n)) := by
  unfold direct
  rw [block_sum_pow h (fun i => (W.inverse_power hs i).onP)
    (fun i => (W.inverse_power hs i).onQ') hn]
  simp only [pow_mul]

theorem traceMultiplier (H : Pauli.Physical S) (hs : 0 < scale) (h : Sectors P) :
    ∃ n : ℕ, 0 < n ∧ n ≤ Fintype.card X ^ Fintype.card I ∧
      (∀ i, ((W.block i).inverse ^ (W.power * n)).trace ≠ 0) ∧
      U.Allows S (∑ i, (W.z i ^ n) • ((W.block i).inverse ^ (W.power * n))) := by
  obtain ⟨n,hn,hb,ht⟩ := simultaneous P _ _ (fun i => (W.block i).anchor)
    (W.inverse_power hs)
  refine ⟨n,hn,hb,fun i => by rw [pow_mul]; exact ht i,?_⟩
  rw [← W.direct_pow hs h hn]
  clear ht hb
  have hd : U.Allows S W.direct := by
    unfold direct
    exact W.gate
  induction n with
  | zero => exact Placement.allows_one H.identity H.ports
  | succ n ih =>
    by_cases e : n = 0
    · subst n
      simpa only [Nat.zero_add,pow_one] using hd
    rw [pow_succ]
    exact (ih (Nat.pos_of_ne_zero e)).mul hd

end Periodic
end Holant.Pauli.Route
