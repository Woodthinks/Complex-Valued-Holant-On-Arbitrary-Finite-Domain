import Holant.ClassicalPeriodEndpoints
import Holant.ClassicalRouteMoment

/-!
# Repetition under one label

The controls remain fixed when a map is powered. This differs from
independent visits to a cut. Taking the physical trace of the register
then weights each entry by its positive rank.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D I A : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  [Fintype I] [Fintype A] [DecidableEq A]
  {U : Placement α D X} {W : Placement α D A} {E : I → Op A} {M N : I → Map X X}

theorem repeat_compose (H : Physical S) (f : Code S W E)
    (h : Available S W E U.dual U M) (k : Available S W E U.dual U N) :
    Available S W E U.dual U (fun i => N i * M i) := by
  have hr : (U.dual.pair U).Allows S 1 := Placement.allows_one H.identity H.ports
  have ht : (U.pair U.dual).Allows S (Triangle.wire X) := H.wire U
  have lo := (interleave U.dual U U U.dual).seq ((same _).parallel (swap U U.dual))
  have hp := ((same W).parallel lo).move (fiber H f.sectors h k)
  rw [control_move] at hp
  have hv : (W.pair ((U.dual.pair U).pair (U.pair U.dual))).Allows S
      (Register.control E (fun i => joined (M i) (N i))) := hp
  have he := hv.mul (independent H f (hr.pair ht))
  rw [f.sectors.mul] at he
  have ha := ((assoc W (U.dual.pair U) (U.pair U.dual)).move he).left
  rw [control_left] at ha
  simp only [contract] at ha
  exact ha

theorem repeat_available (H : Physical S) (f : Code S W E)
    (h : Available S W E U.dual U M) {n : ℕ} (hn : 0 < n) :
    Available S W E U.dual U (fun i => M i ^ n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n; simpa using h
    simp only [pow_succ]
    exact repeat_compose H f h (ih (by omega))

theorem powered_return (H : Physical S) (f : Code S W E)
    (h : Available S W E U.dual U M) {n : ℕ} (hn : 0 < n) :
    U.Allows S (∑ i, (E i).trace • (partialTrace (M i ^ n))ᵀ) := by
  have hv := partial_realized H f (repeat_available H f h hn)
  have he := allows_dual (((swap U.dual W).move hv).left)
  rw [double_dual] at he
  refine Eq.mp (congrArg (U.Allows S) ?_) he
  ext x y
  simp only [Matrix.transpose_apply,left,Matrix.of_apply,Matrix.submatrix_apply,Equiv.prodComm_apply,
    Prod.swap_prod_mk,Register.control,Matrix.sum_apply,Matrix.smul_apply,Matrix.kronecker_apply,
    smul_eq_mul,trace,Matrix.diag_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

end Route

end Holant.Pauli

