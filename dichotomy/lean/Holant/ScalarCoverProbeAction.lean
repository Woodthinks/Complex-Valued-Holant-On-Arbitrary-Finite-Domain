import Holant.ScalarCoverProbeColumn
import Holant.ClassicalPacketFacing

/-! Selecting a nonzero action on either orientation of a matrix
wire. The scalar recoverable from the sector is its complex rank. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Oracle.Chart.Transfer JointFrame Quadratic Descent Channel Channel.Filtration Pauli Many.Local
open scoped Classical ComplexOrder

variable {K L D : Type} [Field K] [Field L] [Fintype D] [DecidableEq D]
  {ν : Place L} {φ : K →+* L} {a : ChartFrame D D L}

omit [DecidableEq D] in
theorem probe_trace_unit {I : Type} {E : I → Channel.Op D} {p : ℕ} [CharP L p]
    (large : Fintype.card D < p) (sectors : Conditional.Sectors E) (i : I) :
    ∃ w : ν.Aˣ,ν.A.subtype w.val = (trace (E i))⁻¹ := by
  have projection : Corners.Projection ⊤ (E i) := ⟨trivial,sectors.adj i,sectors.idem i⟩
  have pos : 0 < (E i).rank := by
    refine Nat.pos_of_ne_zero fun h => (sectors.strict i).ne' ?_
    rw [projection.trace_eq_rank,h,Nat.cast_zero]
  have unit : IsUnit ((E i).rank : ν.A) := by
    rw [ν.A.valuation_eq_one_iff,← ν.unit_iff,map_natCast]
    intro zero
    exact ((Matrix.rank_le_card_width (E i)).trans_lt large).not_ge
      (Nat.le_of_dvd pos ((CharP.cast_eq_zero_iff L p _).mp zero))
  refine ⟨unit.unit⁻¹,eq_inv_of_mul_eq_one_left ?_⟩
  rw [projection.trace_eq_rank,← map_natCast ν.A.subtype,← map_mul,
    show (unit.unit⁻¹).val * ((E i).rank : ν.A) = 1 from unit.unit.inv_val,map_one]

def probeFace (side : Bool) (Q : Relay.Label D K) : Relay.Label D K := if side then Qᵀ else Q

def probeFrame (side : Bool) (a : ChartFrame D D L) := if side then a.dual else a

theorem probe_measurement {A : Channel.Op D} {Q : Relay.Label D K} (w : ν.Aˣ)
    (mass : trace (ν.A.subtype w.val • Channel.outer A) = 1)
    (h : a.HoldsMatrixSector ν φ (ν.A.subtype w.val • Channel.outer A) Q) (side : Bool) :
    probeFace side Q ≠ 0 ∧ ∀ z : D × D,probeColumn (probeFace side Q) z ≠ 0 →
      ProbeLift ν φ (probeFrame side a) (faceAction side A) (probeColumn (probeFace side Q) z) := by
  have measured : (probeFrame side a).HoldsMatrixSector ν φ
      (ν.A.subtype w.val • Channel.outer (faceAction side A)) (probeFace side Q) := by
    rw [← faceMatrix_outer]
    cases side
    · exact h
    · exact h.transpose
  have norm : trace (ν.A.subtype w.val • Channel.outer (faceAction side A)) = 1 := by
    rw [← faceMatrix_outer]
    cases side <;> simpa [faceMatrix] using mass
  refine ⟨?_,fun z nz => ProbeLift.of_column w norm measured z nz⟩
  obtain ⟨T,along,read⟩ := measured
  have tr := along.trace_pair
  rw [probeColumn_trace_change,norm] at tr
  have one : trace T = 1 := by
    obtain ⟨r,up,low⟩ := tr
    have eq : r = 1 := ν.A.subtype_injective (up.trans (map_one _).symm)
    rw [← low,eq,map_one]
  intro zero
  let u := (probeFrame side a).numeric
  have null : (u.pair u.dual).push T = (u.pair u.dual).push 0 := by
    rw [← read,zero,BasisMap.push_zero]
    exact Matrix.ext fun _ _ => map_zero φ
  rw [(u.pair u.dual).push_injective null,Matrix.trace_zero] at one
  exact zero_ne_one one

omit [DecidableEq D] in
theorem probe_read_columns [Nonempty D] {X : Type} {enc : X → Oracle.Word} {R : X → Type}
    [∀ x,Field (R x)] {e : Index R} (ops : e.RingOps false (fun _ => True) enc)
    (B : ∀ x,Relay.Label D (R x)) (read : MatRead enc e B) (live : ∀ x,B x ≠ 0) :
    ∃ z : X → D × D,(∀ x,probeColumn (B x) (z x) ≠ 0) ∧
      MatRead enc e (fun x => probeColumn (B x) (z x)) := by
  have witness (x : X) : ∃ z,probeColumn (B x) z ≠ 0 := by
    by_contra! dead
    exact live x (Matrix.ext fun i j =>
      congrArg (fun A : Matrix D D (R x) => A i.1 i.2) (dead j))
  have get (z : D × D) : MatRead enc e (fun x => probeColumn (B x) z) :=
    fun i j => read (i,j) z
  obtain ⟨z,hz,valid⟩ := Known.witness (fun x z => probeColumn (B x) z ≠ 0)
    (fun z => ((get z).eq (MatRead.zero ops _ _)).not) witness
  refine ⟨z,valid,fun i j => ?_⟩
  exact hz.branch (fun q x => Encoding.unary (e.slot x (probeColumn (B x) q i j)).val)
    (fun q => get q i j)

end Holant.Oracle.Chart.Weyl
