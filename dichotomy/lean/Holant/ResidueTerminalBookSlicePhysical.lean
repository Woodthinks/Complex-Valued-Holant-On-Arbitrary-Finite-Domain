import Holant.ResidueTerminalPairedCoordinates
import Holant.ResidueTerminalBookPhysicalBlock
import Holant.ResidueTerminalBookBond
import Holant.MachineRouteBridgeGauge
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

/-- Any nonzero selected book slice is the physical bond matrix in the
rowFrame coordinates, up to one nonzero scalar. -/
theorem book_bond_slice_projective {scale : ℂ} (scaleLive : scale ≠ 0)
    (Q : Change.Paired (scale • (W).ketAt f v a.val) i j)
    (slice : PairRest (D := (W).Row v a.val) i j)
    (live : readPairColumn i j different ((book.table v).g a) slice ≠ 0) :
    ∃ c : ℂ,c ≠ 0 ∧
      readPairColumn i j different ((book.table v).g a) slice =
        c • ((rowFrame n.placement.slots v a.val i).val * Q.W *
          ((rowFrame n.placement.slots v a.val j).val)ᵀ) := by
  let κ := (book.table v).κ a
  let U (p : (W).Positions v) := (rowFrame n.placement.slots v a.val p).val
  have κLive : κ ≠ 0 := (book.table v).phase_ne_zero a
  obtain ⟨base,pivot,cut⟩ := paired_coordinates different Q
  have row : Change.kron U *ᵥ (scale • (W).ketAt f v a.val) =
      (scale * κ) • (book.table v).g a := by
    rw [Matrix.mulVec_smul]
    funext z
    change scale * ket n.placement.slots f v a.val z = (scale * κ) * (book.table v).g a z
    rw [(book.table v).form a z]
    ring
  have shape : ∃ c : ℂ,(book.table v).g a =
      c • (Change.kron U *ᵥ (scale • (W).ketAt f v a.val)) := by
    refine ⟨(scale * κ)⁻¹,?_⟩
    rw [row,smul_smul,inv_mul_cancel₀ (mul_ne_zero scaleLive κLive),one_smul]
  exact selectedPairColumn_projective i j different U (scale • (W).ketAt f v a.val)
    ((book.table v).g a) Q.W base pivot cut shape slice live

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
