import Holant.ResidueNativeBookFactors
import Holant.ResidueTerminalBookBondInvertible
import Holant.MachineRouteWeightedPair

/-! The actual native bond slice is obtained from the book slice by
invertible weights on each end and one invertible spectator scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Chart.Transfer Oracle.Transfer
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original
local notation "B" => n.placement.viewed

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

/-- Keep the selected native factors over the place ring itself. Both
the complex and residue slice factorizations then use the same units. -/
theorem native_slot_factors_integral :
    ∃ (c : n.place.Aˣ) (h : ∀ i,(W).Row v a.val i → n.place.Aˣ)
      (ref : Config ((W).Row v a.val)),
      (∀ x : Config ((W).Row v a.val),
        n.actualPrimal v ((B).word v a.val x) =
          (c.val * ∏ i,(h i (x i)).val) * book.bookLift v a x) ∧
      (∀ i ∈ (W).retainedAt f v a.val,∀ u,h i u = 1) ∧
      ∀ i u,n.place.A.subtype (h i u).val =
        book.nativeSlotPart v a i u / book.nativeSlotPart v a i (ref i) := by
  obtain ⟨c,h,ref,eq,retained,ratio⟩ := book.native_slot_factors_details v a
  refine ⟨c,h,ref,?_,retained,ratio⟩
  intro x
  apply n.place.A.subtype_injective
  simp only [map_mul,map_prod,book.bookLift_complex]
  exact eq x

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
