import Holant.ResidueTerminalPlacedPacket
import Holant.ChannelFlagRegisteredCharts

/-! The uniform chart menu selected before the input supplies the
same-place registered packet for every witnessed point. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.Weyl
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  (n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y)

theorem placed_row_packets (menu : EmpiricalScan.RegisteredChartMenu D M R) :
    ∃ A : ∀ x (hx : n.scan.Selection.witnessed x),
        AlgebraicChart (Fintype.card D) (n.placement.rowRegister x hx),
      (∀ x hx i,pack (A x hx).U (A x hx).V (A x hx).P.val i ∈ R.values) ∧
      ∀ x hx,∃ Q : Fin (n.placement.packet x hx).n →
          Matrix (SpaceAt x × SpaceAt x) (SpaceAt x × SpaceAt x) k,
        (∀ i,Along n.place (n.placement.rowRegister x hx i) (Q i)) ∧
          Cut Q ∧ Applicable (Fintype.card D) Q := by
  obtain ⟨A,listed⟩ := menu n.placement
  refine ⟨A,listed,?_⟩
  intro x hx
  exact placed_row_packet n x hx (A x hx) (listed x hx)

end Holant.Oracle.Modular.UniformNormalMenus
