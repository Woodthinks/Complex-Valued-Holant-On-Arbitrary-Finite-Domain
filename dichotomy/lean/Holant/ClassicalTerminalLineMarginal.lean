import Holant.ClassicalHistoryDependentLines
import Holant.ClassicalRouteOrdinaryReturn
import Holant.MachineFuseLift
import Holant.ClassicalGroup
import Holant.ClassicalComplete

/-! A packet line carries its physical sector in its ordinary-wire
marginal, including the spectator normalization. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Cook.Directed
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X A B I : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
  [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B] [Fintype I] [AddCommGroup I]
  (U : Matrix X (A × B) ℂ) (T : Projective A I)

omit [DecidableEq A] [DecidableEq B] in
theorem packet_normalizer_positive : 0 < History.normalizer A B := by
  unfold History.normalizer
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)) (mul_pos pos pos)

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem packet_line_marginal (isometry : Uᴴ * U = 1) (i : I) :
    Channel.left (History.normalizer A B • Channel.outer (Slot.action U (T.U i))) =
      History.normalizer A B • (U * Uᴴ) := by
  rw [Channel.left_smul]
  change History.normalizer A B •
      Channel.left (vecMulVec (pack (Slot.action U (T.U i))) (star (pack (Slot.action U (T.U i))))) = _
  rw [left_outer,Slot.action_star,Slot.action_mul isometry,mul_eq_one_comm.mp (T.unit i),Slot.action_one]

def packetLine (i : I) : Op (X × X) :=
  expand (lift U) (T.lineProjector i)

omit [Fintype X] [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem packetLine_formula (i : I) :
    packetLine U T i = History.normalizer A B • Channel.outer (Slot.action U (T.U i)) :=
  History.line_formula U T i

omit [Fintype X] [DecidableEq X] [Nonempty B] in
theorem packetLine_total : ∑ i,packetLine U T i = space U := by
  calc
    _ = expand (lift U) (∑ i,T.lineProjector i) := (expand_sum _ _).symm
    _ = expand (lift U) 1 := by rw [T.line_resolution.total]
    _ = space U := by simp [Channel.expand,space]

omit [DecidableEq X] in
theorem packetLine_trace (isometry : Uᴴ * U = 1) (i : I) : trace (packetLine U T i) = 1 := by
  rw [packetLine,expand_trace (iso isometry),T.line_unit,Frame.unit_trace]
  simp

omit [DecidableEq X] in
theorem packetLine_sectors (isometry : Uᴴ * U = 1) : Conditional.Sectors (packetLine U T) where
  adj i := (expand_pos (lift U) ((show Conditional.Sectors T.lineProjector from
    ⟨T.line_resolution.adj,T.line_resolution.idem,T.line_resolution.orth,T.line_resolution.nz⟩).positive i)).isHermitian.eq
  idem i := by
    unfold packetLine
    rw [expand_mul (iso isometry),T.line_resolution.idem]
  orth i j ne := by
    unfold packetLine
    rw [expand_mul (iso isometry),T.line_resolution.orth _ _ ne]
    simp [Channel.expand]
  live i := by
    intro zero
    apply T.line_resolution.nz i
    have pulled := congrArg (expand (lift U)ᴴ) zero
    unfold packetLine at pulled
    rw [expand_pull (iso isometry)] at pulled
    simpa [Channel.expand] using pulled

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem packetLine_marginal (isometry : Uᴴ * U = 1) (i : I) :
    Channel.left (packetLine U T i) = History.normalizer A B • (U * Uᴴ) := by
  rw [packetLine_formula]
  exact packet_line_marginal U T isometry i

omit [DecidableEq X] [Nonempty A] in
theorem packetLine_guard (isometry : Uᴴ * U = 1) (i : I) :
    space U * packetLine U T i = packetLine U T i := by
  simp only [space,packetLine,Channel.expand,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lift U)ᴴ (lift U),iso isometry,Matrix.one_mul]

omit [DecidableEq X] [Nonempty A] in
theorem packetCopy_guard (isometry : Uᴴ * U = 1) :
    (space U ⊗ₖ space U) *
        expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector) =
      expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector) := by
  rw [← MatchedSpace.control_expand]
  simp only [Register.control,Matrix.mul_sum,← Matrix.mul_kronecker_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (space U * packetLine U T i) ⊗ₖ (space U * packetLine U T i) =
    packetLine U T i ⊗ₖ packetLine U T i
  rw [packetLine_guard U T isometry i]

omit [DecidableEq X] in
theorem packetCopy_square (isometry : Uᴴ * U = 1) :
    let C := expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector)
    C * Cᴴ = C := by
  let C := Register.control (packetLine U T) (packetLine U T)
  have sectors := (packetLine_sectors U T isometry).square
  have positive : C.PosSemidef := by
    change (∑ i,(packetLine U T i) ⊗ₖ (packetLine U T i)).PosSemidef
    exact Matrix.posSemidef_sum _ fun i _ => sectors.positive i
  have idem : C * C = C := by
    change (∑ i,(packetLine U T i) ⊗ₖ (packetLine U T i)) *
      (∑ i,(packetLine U T i) ⊗ₖ (packetLine U T i)) = _
    exact sectors.sum_idem
  change expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector) * _ = _
  rw [← MatchedSpace.control_expand]
  change C * Cᴴ = C
  rw [positive.isHermitian.eq,idem]

omit [DecidableEq X] in
theorem packetCopy_guard_both (isometry : Uᴴ * U = 1) :
    let G := space U ⊗ₖ space U
    let C := expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector)
    G * C * G = C := by
  let G := space U ⊗ₖ space U
  let C := expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector)
  have left : G * C = C := packetCopy_guard U T isometry
  have square : C * Cᴴ = C := packetCopy_square U T isometry
  have adj : Cᴴ = C := by
    have eq := congrArg Matrix.conjTranspose square
    have eq' : C * Cᴴ = Cᴴ := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using eq
    exact eq'.symm.trans square
  have guardAdj : Gᴴ = G := by
    simp only [G,Matrix.conjTranspose_kronecker,(space_positive U).isHermitian.eq]
  have right : C * G = C := by
    have eq := congrArg Matrix.conjTranspose left
    simpa only [Matrix.conjTranspose_mul,adj,guardAdj] using eq
  change G * C * G = C
  rw [left,right]

end Holant.Pauli.Slot.Hilbert
