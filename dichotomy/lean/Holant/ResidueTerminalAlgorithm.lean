import Holant.MachineRegisteredActualContraction
import Holant.MachineFibreSeedCopies
import Holant.MachineRegisteredSeedRun
import Holant.ResidueSeedRecognition

/-! The extension and its tables are produced before the graph is
contracted. All row, path and scalar tests use the same physical gauge. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Integral Pauli Oracle.Chart
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {T : Integral.Model F} {b : ℕ} {M N R : FiniteForm.Menu}
  {period : ℕ} {positive : 0 < period}

set_option maxHeartbeats 2800000 in
theorem compile_seed :
    CompilesSeedJoint (T := T) (b := b) (M := M) (N := N)
      (E := coverExclusions D b M N R positive) := by
  intro X enc G p K Ω J k fk prime ck o alg closed co j fj dec kj cj ρ e i₀ l z
    m book orbit scan θ heads S joint data indexed _input _counts live _nonprod
    J₀ j₀ fj₀ cj₀ kj₀ j₀j tower j₀Ω deg fixed
  have square := TerminalProjectors.actual_square (model := m) (p := p)
  have small := TerminalProjectors.actual_large (model := m) (p := p)
  have recognition := heads.seed_recognition joint book deg fixed square small
  have copies := heads.seed_labels_exist joint book deg fixed square small
  exact heads.actual_contraction joint book data indexed orbit live recognition copies

theorem runs_terminal :
    RunsBookedTerminal (T := T) (b := b) (M := M) (N := N)
      (E := coverExclusions D b M N R positive) :=
  CompilesSeedJoint.run (T := T) (b := b) (M := M) (N := N)
    (E := coverExclusions D b M N R positive)
    (compile_seed (T := T) (b := b) (M := M) (N := N) (R := R) (positive := positive))

end Holant.Oracle.Modular.UniformNormalMenus
