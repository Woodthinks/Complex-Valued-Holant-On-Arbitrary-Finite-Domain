import Holant.MachineRegisteredPacketSpecialize
import Holant.ScalarBookedData
import Holant.MachineRelayCut

/-! The registered line packet chosen by the actual placement has a
single same-place residue packet and an applicable Weyl chart. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
noncomputable section

namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Relay
open scoped Classical

variable {D I : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  [Fintype I] [AddCommGroup I] (T : Projective D I)
  (U V : Op D) (uv : U * V = 1) (vu : V * U = 1)

include vu in
theorem changed_cut : Cut (T.changed U V) := by
  constructor
  · intro i
    unfold changed
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Stack.action V U) (Stack.action U V),Stack.inv vu,
      Matrix.one_mul,← Matrix.mul_assoc (T.lineProjector i), T.line_resolution.idem]
  · intro i j ne
    unfold changed
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (Stack.action V U) (Stack.action U V),Stack.inv vu,
      Matrix.one_mul,← Matrix.mul_assoc (T.lineProjector i),T.line_resolution.orth i j ne,Matrix.zero_mul,Matrix.mul_zero]
  · intro i zero
    have tr := T.changed_trace vu i
    rw [zero,Matrix.trace_zero] at tr
    exact zero_ne_one tr

end Holant.Pauli.Projective

namespace Holant.Oracle.Modular.UniformNormalMenus
open Matrix Channel Pauli Cook.Directed Descent Channel.Filtration Many.Restart
  Pauli.Sites.Selection Pauli.Sites.Selection.Plan.Viewed Change
  Oracle.Chart Oracle.Chart.Transfer Oracle.Chart.Weyl
open Channel.Filtration.ReplayOp
open scoped Classical

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
  {F : Alphabet D} {G : Instance F} {k : Type} [Field k] {b : ℕ}
  {M J R : FiniteForm.Menu} {period : ℕ} {positive : 0 < period}
  {y : Physical.Input k D (ports G)}
  (n : EmpiricalScan.NormalModel (Many.ends G) b M (bookPalette D b M J)
    (bookExclusions D b M J (coverExclusions D b M J R positive)) y)

/-- The packet is indexed by the actual selected physical point, with
one independent residue line for each original projective label. -/
theorem placed_row_packet (x : n.scan.Selection.Point) (hx : n.scan.Selection.witnessed x)
    (A : AlgebraicChart (Fintype.card D) (n.placement.rowRegister x hx))
    (listed : ∀ i,pack A.U A.V A.P.val i ∈ R.values) :
    ∃ Q : Fin (n.placement.packet x hx).n → Matrix (SpaceAt x × SpaceAt x) (SpaceAt x × SpaceAt x) k,
      (∀ i,Along n.place (n.placement.rowRegister x hx i) (Q i)) ∧
      Cut Q ∧ Applicable (Fintype.card D) Q := by
  let _ : CharP k n.p := n.characteristic
  have avoid : n.place.Avoids (R.values ∪ R.conjugate.values) := by
    intro z hz nonzero
    exact n.conditions.extraUnits z (.inr (.inl (.inr hz))) nonzero
  have entries (i : Fin (n.placement.packet x hx).n) (a b : SpaceAt x × SpaceAt x) :
      n.placement.rowRegister x hx i a b ∈ n.place.A := by
    let value := n.placement.rowRegister x hx i a b
    by_cases zero : value = 0
    · change value ∈ n.place.A
      rw [zero]
      exact n.place.A.zero_mem
    · have listed := n.placement.rowRegister_entry x hx i a b
      have good := n.conditions.extraUnits value (.inr (.inr (.inr (.inl listed)))) zero
      exact (n.place.A.valuation_le_one_iff value).mp good.le
  let packet := (n.placement.packet x hx).T
  let U := (chosen n.placement.slots x).val
  let V := Uᴴ
  have vu : V * U = 1 := Matrix.mem_unitaryGroup_iff'.mp (chosen n.placement.slots x).property
  have cut : Cut (n.placement.rowRegister x hx) := packet.changed_cut U V vu
  have trace (i : Fin (n.placement.packet x hx).n) :
      (n.placement.rowRegister x hx i).trace = 1 := packet.changed_trace vu i
  have largeSq : Fintype.card D ^ 2 < n.p :=
    (max_lt_iff.mp (max_lt_iff.mp n.conditions.scanBound).2).1
  have large : Fintype.card D < n.p := by have h : 0 < Fintype.card D := Fintype.card_pos; nlinarith
  have unitB : (Fintype.card A.B : k) ≠ 0 := by
    have bound := A.sizeB.trans_lt large
    have pos : 0 < Fintype.card A.B := Fintype.card_pos
    intro zero
    have dvd := (CharP.cast_eq_zero_iff k n.p _).mp zero
    exact bound.not_ge (Nat.le_of_dvd pos dvd)
  exact A.specialize_packet n.place listed avoid entries cut trace unitB

end Holant.Oracle.Modular.UniformNormalMenus
