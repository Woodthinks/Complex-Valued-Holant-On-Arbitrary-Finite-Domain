import Holant.DichotomyMatched
import Holant.ResidueTerminalAlgorithm

/-! Discharge the residual evaluator and combine the two directions
of the directed test. The concrete LP implementation is linked by
Compatibility.LinearProgramming.Full. -/
set_option autoImplicit false

namespace Holant
open Oracle Oracle.Modular.UniformNormalMenus

theorem uniform_terminal_evaluation : UniformTerminalEvaluation := by
  intro D _ _ _ F b n M J R hn
  exact runs_terminal (T := Integral.model F) (b := b) (M := M) (N := J) (R := R) (positive := hn)

theorem terminal_evaluation : BookedTerminalEvaluation :=
  uniform_terminal_evaluation.booked

theorem dichotomy_using_lp (solver : LP.Solver) : FullDichotomy :=
  full_of_booked_terminal solver terminal_evaluation

end Holant
