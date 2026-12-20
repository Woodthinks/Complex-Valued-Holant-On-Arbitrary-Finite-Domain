import Compatibility.LinearProgramming.Dichotomy
import Holant.DichotomyBooked

/-! The ordered booked evaluator feeds the sparse-prime reconstruction
and the already established hardness alternative. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Compatibility
open Channel.Filtration Oracle.Modular Oracle.Modular.UniformNormalMenus Pauli

theorem full_of_booked_terminal
    (terminal : ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D]
      (F : Alphabet D) (b n : ℕ) (M J R : FiniteForm.Menu) (hn : 0 < n),
      (∀ i : F.Label, F.degree i ≤ b) →
      RunsBookedTerminal (T := Integral.model F) (b := b) (M := M) (N := J)
        (E := coverExclusions D b M J R hn)) :
    FullDichotomy := by
  apply Holant.full_of_booked_terminal solver
  intro D _ _ _ F _ b n M J R hn arity _ _
  exact terminal D F b n M J R hn arity

end Holant.Compatibility
