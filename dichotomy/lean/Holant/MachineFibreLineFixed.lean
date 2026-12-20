import Holant.ResidueTerminalTraceUnitCompare
import Holant.ResidueNativeSlotParts

/-! Native phases of registered physical positions are constant in
the letter. Their normalized units fix each marked sector entry. -/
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

theorem native_unit_at_hit (q : (W).Formal) (j : (W).J q.1)
    (active : (W).hit f ⟨q.1,j,q.2⟩)
    (x : ((W).item q.1).L.T j q.2) : book.formalSectorNativeUnit q j x = 1 := by
  classical
  by_cases present : ∃ a : Occupied W f q.1.1,a.val q.1.2 = j
  · obtain ⟨a,rfl⟩ := present
    let i : (W).Positions q.1.1 := ⟨q.1.2,q.2⟩
    obtain ⟨_,h,ref,_,fixed,ratio⟩ := book.native_slot_factors_details q.1.1 a
    have u := (book.native_trace_formal_unit q.1.1 a i (h i) (ref i) (ratio i)).1 x
    have one := fixed i (((W).retained_iff f q.1.1 a.val i).mpr active)
    rw [one,one,one_mul] at u
    exact u.symm
  · rw [formalSectorNativeUnit,dite_eq_right present]

theorem native_outer_at_hit (P : n.Playback) (q : (W).Formal) (j : (W).J q.1)
    (active : (W).hit f ⟨q.1,j,q.2⟩)
    (y : Oracle.Chart.JointFrame.Word (((W).item q.1).L.T j)) :
    P.formalOuterUnit q (book.formalSectorNativeUnit q) ((B).loc q.1 ⟨j,y⟩) = 1 := by
  rw [P.formalOuterUnit_at,book.native_unit_at_hit q j active,inv_one]

end Holant.Oracle.Modular.UniformNormalMenus.NormalBook
