import Holant.ResidueTerminalPairedCoordinates
import Holant.ResidueTerminalBookBond
import Holant.MachineRouteNormalizePair

/-! Every physical bond has a nonzero proportional book slice,
including bonds whose two slots belong to the retained register. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section

namespace Holant.Pauli.Slot.Toral
open Matrix
open scoped Classical ComplexOrder

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {M : Matrix X Y ℂ}

theorem Proportional.transpose (h : Proportional M) : Proportional Mᵀ := by
  obtain ⟨c,hc,left,right⟩ := h
  refine ⟨c,hc,?_,?_⟩
  · rw [show Mᵀᴴ = Mᴴᵀ from rfl,← Matrix.transpose_mul,right,
      Matrix.transpose_smul,Matrix.transpose_one]
  · rw [show Mᵀᴴ = Mᴴᵀ from rfl,← Matrix.transpose_mul,left,
      Matrix.transpose_smul,Matrix.transpose_one]

end Holant.Pauli.Slot.Toral

namespace Holant.Oracle.Modular.UniformNormalMenus.NormalBook
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart.Weyl Oracle.Transfer Slot.Toral
open Channel.Filtration.ReplayOp
open scoped Classical ComplexOrder

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J : FiniteForm.Menu} {E : Set ℂ} {y : Physical.Input k D (ports G)}
  {n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J) (bookExclusions D b M J E) y}
  (book : NormalBook n)
local notation "W" => n.scan.Selection
local notation "f" => n.scan.r.updated n.scan.adjusted book.original

variable (v : Fin G.vertices) (a : Occupied (n.scan.Selection) (n.scan.r.updated n.scan.adjusted book.original) v)
  (T : Block (A:=n.scan.diagonal) (F:=n.placement.slots) («f»:=(n.scan.r.updated n.scan.adjusted book.original)) v a.val)
  (i j : (n.scan.Selection).Positions v) (different : i ≠ j)

/-- A nonzero slice is a nonzero multiple of the original paired
factor after the physical row-frame unitary changes. -/
theorem bond_slice_proportional (bond : T.ready.Bond i j) :
    ∃ z : PairRest (D := (W).Row v a.val) i j,
      readPairColumn i j different ((book.table v).g a) z ≠ 0 ∧
      Proportional (readPairColumn i j different ((book.table v).g a) z) := by
  obtain ⟨Q⟩ := bond.extract
  let t := T.c
  let κ := (book.table v).κ a
  let U (p : (W).Positions v) := (rowFrame n.placement.slots v a.val p).val
  have tLive : t ≠ 0 := fun z => T.nz (by simp [t,z])
  have κLive : κ ≠ 0 := (book.table v).phase_ne_zero a
  obtain ⟨base,pivot,cut⟩ := paired_coordinates different Q
  have row : Change.kron U *ᵥ (t • (W).ketAt f v a.val) =
      (t * κ) • (book.table v).g a := by
    rw [Matrix.mulVec_smul]
    funext z
    change t * ket n.placement.slots f v a.val z = (t * κ) * (book.table v).g a z
    rw [(book.table v).form a z]
    ring
  have shape : ∃ c : ℂ,(book.table v).g a = c • (Change.kron U *ᵥ (t • (W).ketAt f v a.val)) := by
    refine ⟨(t * κ)⁻¹,?_⟩
    rw [row,smul_smul,inv_mul_cancel₀ (mul_ne_zero tLive κLive),one_smul]
  obtain ⟨x,hx⟩ := (book.table v).nonzero_row a
  obtain ⟨⟨⟨u',w'⟩,z⟩,rfl⟩ := (pairWord (D := (W).Row v a.val) i j different).symm.surjective x
  have live : readPairColumn i j different ((book.table v).g a) z ≠ 0 := by
    intro zero
    exact hx (congrFun (congrFun zero u') w')
  obtain ⟨c,hc,eq⟩ := selectedPairColumn_projective i j different U
    (t • (W).ketAt f v a.val) ((book.table v).g a) Q.W base
    pivot cut shape z live
  have flat := ((n.scan.flat book.original).flat v a.val a.property).scaled tLive
  have physical : Proportional Q.W := flat.factor T.ready bond Q
  have left : Proportional (U i) := ⟨1,one_pos,
    by rw [one_smul]; exact Matrix.mem_unitaryGroup_iff.mp (rowFrame n.placement.slots v a.val i).property,
    by rw [one_smul]; exact Matrix.mem_unitaryGroup_iff'.mp (rowFrame n.placement.slots v a.val i).property⟩
  have right : Proportional (U j) := ⟨1,one_pos,
    by rw [one_smul]; exact Matrix.mem_unitaryGroup_iff.mp (rowFrame n.placement.slots v a.val j).property,
    by rw [one_smul]; exact Matrix.mem_unitaryGroup_iff'.mp (rowFrame n.placement.slots v a.val j).property⟩
  refine ⟨z,live,?_⟩
  rw [eq]
  exact ((left.mul physical).mul right.transpose).scale hc

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
