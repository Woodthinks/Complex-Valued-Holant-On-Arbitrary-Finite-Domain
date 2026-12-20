import Holant.ScalarCoverPanelOuter
import Holant.MachineScanFramedPage
import Holant.MachineTraceRead

/-! An unmarked slot is the identity line of its physical sector.
Normalization uses the protected nonzero rank of this projection. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Oracle.Chart
open Matrix JointFrame Oracle.Chart.Transfer Weyl Channel Channel.Filtration Pauli Descent
open scoped Classical MatrixOrder ComplexOrder

variable {K L D Y : Type} [Field K] [Field L] [Fintype D] [DecidableEq D]
  [Fintype Y] [DecidableEq Y] {p : ℕ} [CharP L p]
  {ν : Place L} {φ : K →+* L} {I : Type} {E : I → Channel.Op D}
  {a : ChartFrame D Y L} {P : Matrix Y Y K}

theorem sector_trace_live (large : Fintype.card D < p) (sectors : Conditional.Sectors E)
    (i : I) (u : ReplayOp.View ℂ D) {B : Matrix D D L}
    (h : Along ν (Controlled.conj u.g (E i)) B) : trace B ≠ 0 := by
  have projection : Corners.Projection ⊤ (E i) := ⟨trivial,sectors.adj i,sectors.idem i⟩
  have pos : 0 < (E i).rank := by
    apply Nat.pos_of_ne_zero
    intro zero
    have tr := projection.trace_eq_rank
    rw [zero,Nat.cast_zero] at tr
    exact (sectors.strict i).ne' tr
  have tr := h.trace_pair
  rw [ReplayOp.View.trace,projection.trace_eq_rank] at tr
  rw [tr.number]
  intro zero
  exact ((Matrix.rank_le_card_width (E i)).trans_lt large).not_ge
    (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff L p _).mp zero))

theorem sectorLine_measured (large : Fintype.card D < p) (sectors : Conditional.Sectors E)
    (i : I) (h : a.numeric.Holds ν φ (Controlled.conj a.source.g (E i)) P) :
    (a.numeric.pair a.numeric.dual).Holds ν φ
      (Controlled.conj (a.source.pair a.source.dual).g
        (Display.Code.matrixIdentity (E:=E) i)) (Weyl.sectorLine P) := by
  obtain ⟨B,along,eq⟩ := h
  refine ⟨Weyl.sectorLine B,?_,?_⟩
  · rw [sectorLine_identity sectors]
    change Along ν (stack a.source.g.val a.source.g.inv * Weyl.sectorLine (E i) *
      stack a.source.g.inv a.source.g.val) _
    rw [sectorLine_stack _ _ a.source.g.inv_val]
    exact sectorLine_along along (sector_trace_live large sectors i a.source along)
  · rw [sectorLine_map,eq]
    exact (sectorLine_stack _ _ a.numeric.vu B).symm

omit [DecidableEq D] in
theorem MatRead.sectorLine {X : Type} {enc : X → Oracle.Word} {R : X → Type}
    [∀ x,Field (R x)] {e : Index R} (ops : e.RingOps false (fun _ => True) enc)
    {M : ∀ x,Matrix D D (R x)} (h : MatRead enc e M) :
    MatRead enc e (fun x => Weyl.sectorLine (M x)) :=
  fun i j => ops.mul (ops.inv (MatRead.trace ops h)) (ops.mul (h i.1 i.2) (h j.2 j.1))

end Holant.Oracle.Chart
