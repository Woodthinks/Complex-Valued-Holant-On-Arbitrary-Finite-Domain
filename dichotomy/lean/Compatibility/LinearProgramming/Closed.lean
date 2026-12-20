import Compatibility.LinearProgramming.Flag
import Holant.MachineLive

/-! The remaining contraction problem concerns closed finite-field representatives. -/
set_option autoImplicit false
namespace Holant.Compatibility
open Oracle.Modular
variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}
    {T : Integral.Model F} {good : Instance F → ℕ → Prop}

theorem closed_to_exact (a : OnClosed T good) (b : Sparse good) : Easy F :=
  OnClosed.easy solver a b

theorem live_to_exact (a : OnLive T good) (w : Many.Whole F) (b : Sparse good) :
    Easy F :=
  OnLive.easy solver a w b

end Holant.Compatibility

#print axioms Holant.Compatibility.closed_to_exact

#print axioms Holant.Compatibility.live_to_exact
