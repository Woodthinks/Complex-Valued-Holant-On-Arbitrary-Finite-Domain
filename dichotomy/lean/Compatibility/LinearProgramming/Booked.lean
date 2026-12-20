import Compatibility.LinearProgramming.Flag
import Holant.DichotomyBooked

set_option autoImplicit false
namespace Holant.Compatibility

theorem full_of_terminal_evaluation (run : BookedTerminalEvaluation) : FullDichotomy :=
  full_of_booked_terminal solver run

end Holant.Compatibility
