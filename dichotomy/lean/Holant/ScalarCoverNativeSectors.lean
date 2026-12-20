import Holant.ScalarCoverNativePresentation
import Holant.ScalarCoverNativeSolver

set_option autoImplicit false
set_option maxHeartbeats 520000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Channel Pauli Channel.Filtration Descent Many.Restart Many.Local
open Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)

/-- An arbitrary label tuple either has a vanishing local row or
admits an exact numerical presentation. The latter may still sum to zero. -/
theorem native_sector_cases (edge : Fin G.edges → Equiv.Perm Unit)
    (q : ∀ e, n.scan.Selection.J (headAt (Many.ends G) e)) :
    ((∃ v, n.scan.Selection.ketAt (n.scan.r.updated n.scan.adjusted book.original) v
        (n.placement.viewed.sectorLabels q v) = 0) ∧
      labelledSum (Many.ends G) (n.scan.Selection.J ∘ headAt (Many.ends G)) n.placement.plan.mask q y = 0) ∨
      Nonempty (book.NativeSector edge q) := by
  by_cases live : ∀ v, n.scan.Selection.ketAt (n.scan.r.updated n.scan.adjusted book.original) v
      (n.placement.viewed.sectorLabels q v) ≠ 0
  · obtain ⟨x,h,labels⟩ := n.placement.viewed.compatible_sector_of_live edge q live
    obtain ⟨T,rows,normalized,det⟩ := book.integralPresentation_exists x
    right
    rw [← labels]
    exact book.nativeSector_of_rows edge x T rows normalized det h
  · obtain ⟨v,hv⟩ := not_forall.mp live
    exact .inl ⟨⟨v,not_not.mp hv⟩,book.dead_sector_value q v (not_not.mp hv)⟩

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
