import Holant.ListedClock
import Holant.ListedMove
import Holant.ChannelFlagOrbit

/-! The selected procedure reaches a closed orbit representative. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
open Oracle Oracle.Book Physical
open scoped Classical
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

namespace Data
variable (d : Data D) (s : LP.Solver)

def advance (z : d.State) : d.State := (d.loadState z).move s
def result : d.State := (d.advance s)^[d.clock] d.start

omit [Nonempty D] in
theorem advance_spec (z : d.State) :
    (Terminal d.pin z.1 z.2 ∧ d.advance s z = z) ∨
    Step d.pin z.1 z.2 (d.advance s z).1 (d.advance s z).2 :=
  (d.loadState z).move_spec s

omit [Nonempty D] in
theorem run_spec (n : ℕ) (z : d.State) (hb : bound z.1 z.2 ≤ n) :
    let r := (d.advance s)^[n] z
    ∃ m, Path d.pin z.1 z.2 r.1 r.2 m ∧ Terminal d.pin r.1 r.2 := by
  dsimp only
  induction n generalizing z with
  | zero =>
    rcases d.advance_spec s z with t|e
    · exact ⟨0,.done _ _,t.1⟩
    exact (Nat.not_lt_zero _ (e.decreases.trans_le hb)).elim
  | succ n ih =>
    rcases d.advance_spec s z with t|e
    · rw [Function.iterate_fixed t.2]
      exact ⟨0,.done _ _,t.1⟩
    rw [Function.iterate_succ_apply]
    obtain ⟨m,hp,ht⟩ := ih (d.advance s z) (Nat.le_of_lt_succ (e.decreases.trans_le hb))
    exact ⟨m+1,.next e hp,ht⟩

omit [Nonempty D] in
theorem result_spec :
    ∃ m, Path d.pin d.label d.table (d.result s).1 (d.result s).2 m ∧
      Terminal d.pin (d.result s).1 (d.result s).2 :=
  d.run_spec s d.clock d.start (bound_le _ _)

omit [Nonempty D] in
theorem closed [DecidableEq d.C] (h : Graded d.pin d.label d.table) :
    Packed.Below (Physical.pack d.pin d.table) (Physical.pack d.pin (d.result s).2) ∧
      Packed.Closed (Physical.pack d.pin (d.result s).2) := by
  obtain ⟨m,hp,ht⟩ := d.result_spec s
  exact ⟨path_pack _ _ hp,output _ _ (hp.grading h) ht⟩

end Data
end Holant.Channel.Filtration
