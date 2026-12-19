import Holant.ClassicalPeriodCommon
import Holant.ClassicalPeriodRelation

/-!
# Holonomy of a periodic cut

Each physical row describes all choices in the corresponding number
of periods. A pure return forces every return on the same row of
length q to be pure. Comparing an arbitrary loop to q-period returns
gives a length-dependent power independent of the loop itself.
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

structure Cut (S : Set (Gate G D)) (U : Placement α D X) (P : J → Op X) where
  walk : ℕ → J → J → Map X X → Prop
  powers : Powers (fun n x y => ∃ A, walk n x y A)
  append : ∀ {m n x y z A B}, walk m x y A → walk n y z B → walk (m+n) x z (A*B)
  control : ∀ {n x y A B}, 0 < n → walk n x y A → walk n x y B → Both S U U A B
  transfer : ∀ {n x y A}, 0 < n → walk n x y A → ∃ M p, Step (P x) (P y) M A p

namespace Cut

variable (L : Cut S U P) {n m q : ℕ} {x y : J}

def R (n : ℕ) (x y : J) := ∃ A, L.walk n x y A

theorem repeat_walk (h : L.walk n x x A) (hm : 0 < m) : L.walk (n*m) x x (A ^ m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h₀ : m = 0
    · simpa only [h₀,Nat.zero_add,Nat.mul_one,pow_one] using h
    rw [Nat.mul_succ,pow_succ]
    exact L.append (ih (by omega)) h

def Reference (q : ℕ) (x : J) (B : Map X X) : Prop :=
  1 < (P x).rank ∧ L.walk q x x B ∧ PureLoop (P x) B

variable [DecidableEq D] [Nonempty D] (H : Physical S)

include H in
theorem force (hn : 0 < n) (h : L.Reference n x B) (g : L.walk n x x A) :
    PureLoop (P x) A := by
  obtain ⟨M,p,hm⟩ := L.transfer hn g
  by_cases hp : p
  · exact ⟨M,(propext (iff_true_intro hp)) ▸ hm⟩
  obtain ⟨N,hb⟩ := h.2.2
  have he : Step (P x) (P x) M A False := (propext (iff_false_intro hp)) ▸ hm
  exact (Both.contradiction H (L.control hn h.2.1 g) hb he h.1).elim

omit [DecidableEq D] [Nonempty D] in
theorem reference_power (h : L.Reference q x B) (hn : 0 < n) :
    L.Reference (q*n) x (B ^ n) := by
  refine ⟨h.1,L.repeat_walk h.2.1 hn,?_⟩
  simpa only [Route.word,Nat.sub_zero,pow_zero,mul_one] using
    h.2.2.word h.2.2 hn (Nat.zero_le _)

include H in
theorem period (hq : 0 < q) (h : L.Reference q x B) (hn : 0 < n) (g : L.walk n x x A)
    (hm : 0 < m) (hw : Fintype.card X ^ 4 ≤ m) :
    A ^ (m.factorial*q) = B ^ (m.factorial*n) := by
  have hh := L.reference_power h hn
  have ht := L.repeat_walk g hq
  rw [Nat.mul_comm] at ht
  have hp := Nat.mul_pos hq hn
  have hu := L.force H hp hh ht
  rw [Nat.mul_comm m.factorial q,Nat.mul_comm m.factorial n,pow_mul,pow_mul]
  exact Both.common_power H (L.control hp ht hh.2.1) hu hh.2.2 hm hw

end Cut

end Route

end Holant.Pauli

