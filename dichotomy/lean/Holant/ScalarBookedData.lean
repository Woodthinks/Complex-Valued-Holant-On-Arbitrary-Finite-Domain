import Holant.ScalarUniformOrderedMenus
import Holant.ScalarUniformFrames
import Holant.ScalarPairedView
import Holant.ScalarCoverBookData
import Holant.ScalarBookNormMenu
import Holant.MachineWeylLocated

/-! The exclusion set and terminal book depend only on the alphabet format and finite menus. -/

set_option autoImplicit false
set_option maxHeartbeats 4400000
noncomputable section
namespace Holant.Oracle.Modular.UniformNormalMenus
open Matrix Pauli Channel.Filtration Descent Many.Restart
open Pauli.Sites.Selection.Plan.Viewed Oracle.Chart.Weyl
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

abbrev coverExclusions (D : Type) [Fintype D] (b : ℕ) (M J R : FiniteForm.Menu)
    {n : ℕ} (hn : 0 < n) : Set ℂ :=
  (coverUnitExclusions (bookEntries D b M J) (Fintype.card D) hn ∪ (R.values ∪ R.conjugate.values)) ∪
    ((boundedNormMenu (bookEntries_finite D b M J).toFinset (Fintype.card D ^ b) : Set ℂ) ∪
      protect (Projective.projectorMenu M (Fintype.card D)).values)

theorem finite_coverExclusions (D : Type) [Fintype D] (b : ℕ) (M J R : FiniteForm.Menu)
    {n : ℕ} (hn : 0 < n) : (coverExclusions D b M J R hn).Finite :=
  ((finite_coverUnitExclusions (bookEntries_finite D b M J) _ hn).union
    (R.finite.union R.conjugate.finite)).union
      ((Finset.finite_toSet _).union (protect_finite (Projective.projectorMenu M (Fintype.card D)).finite))

end Holant.Oracle.Modular.UniformNormalMenus

namespace Holant.Oracle.Modular.UniformNormalMenus
open Channel.Filtration Descent Many.Restart Pauli
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Pauli.Sites.Scan
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ}

set_option genSizeOf false in
set_option genInjectivity false in
structure NormalBook {y : Physical.Input k D (ports G)}
    (model : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y) where
  original : ∀ u,Local.Directions (model.scan.r.localDirections u)
  selected : Selected model.placement.charts model.placement.slots
    (model.scan.r.updated model.scan.adjusted original) J
  period : model.scan.Selection.Period (model.scan.r.updated model.scan.adjusted original) model.period
  table : ∀ w,Pauli.Sites.Selection.Plan.Viewed.Book model.placement.slots (model.scan.r.updated model.scan.adjusted original)
    (bookEntries D b M J) w
  covers : model.placement.UnitCover original table
  scaled : model.scan.Selection.BranchScale (model.scan.r.updated model.scan.adjusted original)
    (model.scan.r.updated model.scan.adjusted model.phase)
  phaseUnit : ∀ w, ∃ g : Occupied model.scan.Selection
      (model.scan.r.updated model.scan.adjusted original) w → PhaseFlow.Unit model.place,
    ∀ j x, model.fitted.table w (model.placement.viewed.word w j.val x) =
      (g j).read * (table w).g j x


def BookedNormal (G : Instance F) (k : Type) [Field k] (y : Physical.Input k D (ports G)) : Prop :=
  ∃ m : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y,
    m.Ordered (graphScanPriority G b (Fintype.card D)) (graphScanPriority_earlier G b (Fintype.card D)) ∧
      Nonempty (NormalBook m)

end Holant.Oracle.Modular.UniformNormalMenus
