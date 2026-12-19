import Holant.ChannelFlagListAlgebra
import Holant.ClassicalMassFamily

/-!
# Algebraicity of mass tests in registered coordinates
-/

set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace Holant.Channel.Filtration.Spectra.Algebraic
open Pauli
open scoped Classical
variable {L : Set ℂ}

theorem one (h : Algebraic L) : Algebraic (insert 1 L) := by
  rintro z (rfl | hz)
  · exact isAlgebraic_one
  exact h z hz

theorem stages (h : Algebraic L) (n m : ℕ) : Algebraic (Mass.stages n L m) := by
  induction m with
  | zero => exact h.one
  | succ m ih => exact ih.grow n

theorem unitList (h : Algebraic L) (n : ℕ) : Algebraic (Mass.unitList n L) :=
  (h.multipliers n).mul h.zero

theorem jointList (h : Algebraic L) (n : ℕ) : Algebraic (Mass.jointList n L) :=
  (h.zero.sums n).mul (((h.unitList n).stages n n).zero)

theorem triple (n : ℕ) : Algebraic (Mass.triple n) :=
  ((ranks n).mul (ranks n)).mul (ranks n)

theorem cutList (h : Algebraic L) (n : ℕ) : Algebraic (Mass.cutList n L) :=
  (triple n).mul (h.union (h.jointList n)).zero

theorem tables (h : Algebraic L) (n : ℕ) : Algebraic (Mass.tables n L) :=
  ((h.singles n).zero.sums n).cutList n

theorem scan (h : Algebraic L) (n : ℕ) : Algebraic (Mass.scan n L) :=
  (h.union (h.singles n)).union ((h.tables n).tests n)

end Holant.Channel.Filtration.Spectra.Algebraic
