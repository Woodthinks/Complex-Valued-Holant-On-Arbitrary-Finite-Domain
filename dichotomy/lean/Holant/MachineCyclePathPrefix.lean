import Holant.MachineCyclePath

/-! A finite prefix of a proper formal path remains proper and retains
the original position at each index. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Tour.Path

variable {n : ℕ} (p : Path n) (last : Fin (p.steps + 1))

def «prefix» : Path n where
  steps := last.val
  position i := p.position ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) last.isLt⟩

theorem prefix_position (i : Fin ((p.prefix last).steps + 1)) :
    (p.prefix last).position i =
      p.position ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) last.isLt⟩ := rfl

theorem prefix_start : (p.prefix last).position 0 = p.position 0 := rfl

theorem prefix_proper (proper : p.Proper) : (p.prefix last).Proper := by
  constructor
  · simpa [«prefix»] using proper.1
  · intro i nonzero
    let j : Fin (p.steps + 1) := ⟨i.val,lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) last.isLt⟩
    have nz : j ≠ 0 := by
      intro eq
      apply nonzero
      apply Fin.ext
      exact congrArg (fun t : Fin (p.steps + 1) => t.val) eq
    simpa [«prefix»,j] using proper.2 j nz

end Holant.Oracle.Tour.Path
