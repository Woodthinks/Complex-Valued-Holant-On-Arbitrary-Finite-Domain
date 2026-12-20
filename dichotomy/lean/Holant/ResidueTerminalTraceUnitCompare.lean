import Holant.ResidueTerminalFormalUnits
import Holant.ResidueTerminalUnitRatio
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

/-- A trace's units and the fixed physical-point normalization differ
only by one place unit independent of the slot letter. -/
theorem native_trace_units_compare
    (k : (W).Positions v) (h fixed : (W).Row v a.val k → n.place.Aˣ)
    (ref fixedRef : (W).Row v a.val k)
    (traceRatio : ∀ u,n.place.A.subtype (h u).val =
      book.nativeSlotPart v a k u / book.nativeSlotPart v a k ref)
    (fixedRatio : ∀ u,n.place.A.subtype (fixed u).val =
      book.nativeSlotPart v a k u / book.nativeSlotPart v a k fixedRef) :
    (∀ u,h u = h fixedRef * fixed u) ∧
      Matrix.diagonal (fun u => n.place.reduce (h u).val) =
        n.place.reduce (h fixedRef).val • Matrix.diagonal (fun u => n.place.reduce (fixed u).val) := by
  have live (u : (W).Row v a.val k) : book.nativeSlotPart v a k u ≠ 0 := by
    rw [book.nativeSlotPart_eq_point]
    exact book.nativePointPart_ne_zero v k.1 (a.val k.1) k.2 u
  exact ⟨Oracle.Chart.Transfer.local_unit_ratio_reference n.place _ live h fixed ref fixedRef traceRatio fixedRatio,
    Oracle.Chart.Transfer.local_unit_ratio_diagonal n.place _ live h fixed ref fixedRef traceRatio fixedRatio⟩

/-- Choose the reference attached to this physical slot and compare it
to the h retained with the actual traced pair. -/
theorem native_trace_fixed_point_unit
    (k : (W).Positions v) (h : (W).Row v a.val k → n.place.Aˣ)
    (ref : (W).Row v a.val k)
    (traceRatio : ∀ u,n.place.A.subtype (h u).val =
      book.nativeSlotPart v a k u / book.nativeSlotPart v a k ref) :
    ∃ fixed : (W).Row v a.val k → n.place.Aˣ,
      (∀ u,n.place.A.subtype (fixed u).val =
        book.nativePointPart v k.1 (a.val k.1) k.2 u /
          book.nativePointPart v k.1 (a.val k.1) k.2 (Classical.arbitrary _)) ∧
      (∀ u,h u = h (Classical.arbitrary _) * fixed u) ∧
      Matrix.diagonal (fun u => n.place.reduce (h u).val) =
        n.place.reduce (h (Classical.arbitrary _)).val •
          Matrix.diagonal (fun u => n.place.reduce (fixed u).val) := by
  let chosen : (W).Row v a.val k := Classical.arbitrary _
  obtain ⟨fixed,fixedRatio⟩ := book.native_point_normalized_units v a k chosen
  have ratio' : ∀ u,n.place.A.subtype (fixed u).val =
      book.nativeSlotPart v a k u / book.nativeSlotPart v a k chosen := by
    intro u
    simpa only [book.nativeSlotPart_eq_point] using fixedRatio u
  obtain ⟨same,diag⟩ := book.native_trace_units_compare v a k h fixed ref chosen traceRatio ratio'
  exact ⟨fixed,fixedRatio,same,diag⟩

/-- The traced local unit agrees projectively with the unit already
fixed in the formal-sector SpinFrame. -/
theorem native_trace_formal_unit
    (k : (W).Positions v) (h : (W).Row v a.val k → n.place.Aˣ)
    (ref : (W).Row v a.val k)
    (traceRatio : ∀ u,n.place.A.subtype (h u).val =
      book.nativeSlotPart v a k u / book.nativeSlotPart v a k ref) :
    let formal : (W).Formal := ⟨⟨v,k.1⟩,k.2⟩
    let fixed := book.formalSectorNativeUnit formal (a.val k.1)
    let reference : (W).Row v a.val k := Classical.arbitrary _
    (∀ u,h u = h reference * fixed u) ∧
      Matrix.diagonal (fun u => n.place.reduce (h u).val) =
        n.place.reduce (h reference).val • Matrix.diagonal (fun u => n.place.reduce (fixed u).val) := by
  let formal : (W).Formal := ⟨⟨v,k.1⟩,k.2⟩
  let fixed := book.formalSectorNativeUnit formal (a.val k.1)
  let reference : (W).Row v a.val k := Classical.arbitrary _
  have present : ∃ row : Occupied W f v,row.val k.1 = a.val k.1 := ⟨a,rfl⟩
  have ratio : ∀ u,n.place.A.subtype (fixed u).val =
      book.nativeSlotPart v a k u / book.nativeSlotPart v a k reference := by
    intro u
    have value := book.formalSectorNativeUnit_value formal (a.val k.1) present u
    simpa [formal,fixed,reference,book.nativeSlotPart_eq_point] using value
  exact book.native_trace_units_compare v a k h fixed ref reference traceRatio ratio

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
