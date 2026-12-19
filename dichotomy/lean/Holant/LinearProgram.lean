import Holant.MachineInteger
import Holant.MachineAccess
import Mathlib.Logic.Equiv.Nat
import Mathlib.Data.Nat.Pairing

/-!
# Rational linear systems with a common support point

Equalities have integer coefficients. Variables range over the unit
interval. One query must return a feasible rational point whose positive
coordinates are exactly those positive at some feasible rational point.
The external implementation is in Compatibility/LinearProgramming.
-/
set_option autoImplicit false
namespace Holant.Oracle.LP
open Encoding

structure System where
  rows : ℕ
  cols : ℕ
  coeff : Fin rows → Fin cols → ℤ
  rhs : Fin rows → ℤ

def System.Feasible (d : System) (x : Fin d.cols → ℚ) : Prop :=
  (∀ i, ∑ j, (d.coeff i j : ℚ) * x j = d.rhs i) ∧ ∀ j, 0 ≤ x j ∧ x j ≤ 1

def System.Active (d : System) (j : Fin d.cols) :=
  ∃ x, d.Feasible x ∧ 0 < x j

def System.Correct (d : System) : Option (Fin d.cols → ℚ) → Prop
  | none => ¬∃ x, d.Feasible x
  | some x => d.Feasible x ∧ ∀ j, 0 < x j ↔ d.Active j

def records : List Word → Word
  | [] => [false]
  | a :: l => true :: push a (records l)

def array {n : ℕ} (a : Fin n → Word) := records (List.ofFn a)

def integer (z : ℤ) := (Equiv.intEquivNat z).bits
def rat (q : ℚ) := (Nat.pair (Equiv.intEquivNat q.num) q.den).bits

def System.input (d : System) :=
  push (unary d.rows) (push (unary d.cols)
    (push (array fun i => array fun j => integer (d.coeff i j))
      (array fun i => integer (d.rhs i))))

def result {n : ℕ} : Option (Fin n → ℚ) → Word
  | none => [false]
  | some v => true :: array (fun i => rat (v i))

structure Solver where
  solve : (d : System) → Option (Fin d.cols → ℚ)
  correct : ∀ d : System, d.Correct (solve d)
  run : ∀ {ε : Bool} {ok : Answer → Prop},
    Builds ε ok System.input (fun d => result (solve d))
  numerator : ∀ {ε : Bool} {ok : Answer → Prop},
    Builds ε ok rat (fun q => integer q.num)
  denominator : ∀ {ε : Bool} {ok : Answer → Prop},
    Binary ε ok rat Rat.den

namespace Solver
variable (s : Solver) {d : System}

theorem feasible {x} (h : s.solve d = some x) : d.Feasible x := by
  have g := s.correct d
  rw [h,System.Correct] at g
  exact g.1

theorem maximal {x} (h : s.solve d = some x) (j) : 0 < x j ↔ d.Active j := by
  have g := s.correct d
  rw [h,System.Correct] at g
  exact g.2 j

theorem exists_iff (d : System) : (∃ x, s.solve d = some x) ↔ ∃ x, d.Feasible x := by
  refine ⟨fun ⟨x,hx⟩ => ⟨x,s.feasible hx⟩,?_⟩
  intro e
  cases h : s.solve d with
  | some x => exact ⟨x,rfl⟩
  | none =>
    have g := s.correct d
    rw [h,System.Correct] at g
    exact (g e).elim

end Solver
end Holant.Oracle.LP
