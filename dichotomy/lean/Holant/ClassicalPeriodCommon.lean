import Holant.ClassicalPeriodLetters

/-!
# A bounded common power at a physical cut

At most d⁴ distinct transfer maps can be compared at once. One
collision among d⁴+1 mixed words gives a common positive power by
corner cancellation. The comparison acts directly on conjugations.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  {U : Placement α D X} {P : Op X} {A B E F : Map X X}


theorem Both.collision (H : Physical S) (h : Both S U U A B) (a : PureLoop P A)
    (b : PureLoop P B) {n : ℕ} (hn : 0 < n) (hn' : Fintype.card X ^ 4 ≤ n) :
    ∃ j k, j < k ∧ k ≤ n ∧ Route.word A B n j = Route.word A B n k := by
  let f : Fin (n+1) → Map X X := fun j => Route.word A B n j
  have hx : ¬Function.Injective f := by
    intro he
    have hf (j : Fin (n+1)) := (a.word b hn (Nat.le_of_lt_succ j.isLt)).normalize
    have hh : Fintype.card (Fin (n+1)) ≤ Fintype.card X ^ 4 :=
      width (f := f) H (fun i j _ => h.word H hn (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt)) he (fun i => (hf i).2) (fun i => (hf i).1)
    rw [Fintype.card_fin] at hh
    omega
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨j,k,he,hne⟩ := hx
  rcases lt_or_gt_of_ne hne with hk|hk
  · exact ⟨j,k,hk,Nat.le_of_lt_succ k.isLt,he⟩
  exact ⟨k,j,hk,Nat.le_of_lt_succ j.isLt,he.symm⟩

theorem Both.common_power (H : Physical S) (h : Both S U U A B) (a : PureLoop P A)
    (b : PureLoop P B) {n : ℕ} (hn : 0 < n) (hn' : Fintype.card X ^ 4 ≤ n) :
    A ^ n.factorial = B ^ n.factorial := by
  obtain ⟨j,k,hj,hk,he⟩ := h.collision H a b hn hn'
  obtain ⟨r,hr⟩ := Nat.dvd_factorial (Nat.sub_pos_of_lt hj) ((Nat.sub_le k j).trans hk)
  rw [hr,pow_mul,pow_mul,a.inverse.comparison b.inverse hj hk he]

theorem Both.period_power (H : Physical S) {p q n : ℕ} (ha : 0 < p) (hb : 0 < q)
    (h : Both S U U (A ^ q) (B ^ p)) (a : PureLoop P A) (b : PureLoop P B)
    (hn : 0 < n) (hn' : Fintype.card X ^ 4 ≤ n) :
    A ^ (n.factorial * q) = B ^ (n.factorial * p) := by
  have hx (x : Map X X) {i : ℕ} (hi : 0 < i) (u : PureLoop P x) : PureLoop P (x ^ i) := by
    simpa only [Route.word,Nat.sub_zero,pow_zero,mul_one] using u.word u hi (Nat.zero_le _)
  rw [Nat.mul_comm, Nat.mul_comm n.factorial,pow_mul,pow_mul]
  exact h.common_power H (hx A hb a) (hx B ha b) hn hn'

end Route

end Holant.Pauli

