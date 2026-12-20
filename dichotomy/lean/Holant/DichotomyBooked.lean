import Holant.BouquetPassingHull
import Holant.HardAlternative
import Holant.ResidueBookedMachine
import Holant.ScalarBookedNormalization

/-! Reduction of the positive branch to the uniform terminal computation.
The finite covers and the normal menus are constructed here. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Holant
open Channel.Filtration Oracle Oracle.Modular Oracle.Modular.UniformNormalMenus

def BookedTerminalEvaluation : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
    Directed.Passes F → ∀ (b n : ℕ) (M J R : Pauli.FiniteForm.Menu) (hn : 0 < n),
    (∀ i : F.Label, F.degree i ≤ b) → BookFrames F b n M J →
    BookCovers F b n M J (coverExclusions D b M J R hn) →
    RunsBookedTerminal (T := Integral.model F) (b := b) (M := M) (N := J)
      (E := coverExclusions D b M J R hn)

def BookedTerminalEvaluationWithCharts : Prop :=
  ∀ (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] (F : Alphabet D),
    Directed.Passes F → ∀ (b n : ℕ) (M J R : Pauli.FiniteForm.Menu) (hn : 0 < n),
    (∀ i : F.Label,F.degree i ≤ b) → BookFrames F b n M J →
    BookCovers F b n M J (coverExclusions D b M J R hn) →
    Many.Restart.EmpiricalScan.RegisteredChartMenu D M R →
    RunsBookedTerminal (T := Integral.model F) (b := b) (M := M) (N := J)
      (E := coverExclusions D b M J R hn)

theorem full_of_booked_terminal (solver : LP.Solver)
    (run : BookedTerminalEvaluation) : FullDichotomy := by
  apply full_iff_easy.mpr
  intro D _ _ _ F pass
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers⟩ := exists_uniform_cover_data F
  obtain ⟨menus⟩ := of_booked_covers hb hn (finite_coverExclusions D b M J R hn) frames covers
  exact menus.easy (T := Integral.model F) solver (Many.whole_of_directed pass)
    (RunsBookedTerminal.onLiveWhen hb (run D F pass b n M J R hn hb frames covers))

theorem full_of_booked_terminal_with_charts (solver : LP.Solver)
    (run : BookedTerminalEvaluationWithCharts) : FullDichotomy := by
  apply full_iff_easy.mpr
  intro D _ _ _ F pass
  obtain ⟨b,n,M,J,R,hn,hb,frames,covers,charts⟩ := exists_uniform_cover_data_with_charts F
  obtain ⟨menus⟩ := of_booked_covers hb hn (finite_coverExclusions D b M J R hn) frames covers
  exact menus.easy (T := Integral.model F) solver (Many.whole_of_directed pass)
    (RunsBookedTerminal.onLiveWhen hb (run D F pass b n M J R hn hb frames covers charts))

end Holant
