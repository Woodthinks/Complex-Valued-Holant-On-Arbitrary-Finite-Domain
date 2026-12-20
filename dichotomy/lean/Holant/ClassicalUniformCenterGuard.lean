import Holant.ClassicalUniformCenterLines
import Holant.ClassicalTerminalLineMarginal

/-! Restricting a complete center to its physical matrix-sector leaves
all of its embedded packet lines unchanged. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem paired_guard_outer {S Q : Op (X × X)}
    (sectorHermitian : Sᴴ = S) (lineHermitian : Qᴴ = Q) (fixed : S * Q = Q) :
    Channel.paired S S * Channel.outer Q * Channel.paired S S = Channel.outer Q := by
  have right : Q * S = Q := by
    have h := congrArg Matrix.conjTranspose fixed
    simpa [Matrix.conjTranspose_mul,sectorHermitian,lineHermitian] using h
  have guardHermitian : (Channel.paired S S)ᴴ = Channel.paired S S := by
    rw [Channel.paired_star,sectorHermitian]
  have vector : Channel.paired S S *ᵥ Channel.pack Q = Channel.pack Q := by
    rw [Channel.paired_action,sectorHermitian,fixed,right]
  have back : star (Channel.pack Q) ᵥ* Channel.paired S S = star (Channel.pack Q) := by
    simpa only [Matrix.star_mulVec,guardHermitian] using congrArg star vector
  rw [Channel.outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,back,vector]

omit [DecidableEq X] in
theorem paired_guard_sum {I : Type} [Fintype I] (S : Op (X × X))
    (Q : I → Op (X × X)) (sectorHermitian : Sᴴ = S)
    (lineHermitian : ∀ i,(Q i)ᴴ = Q i) (fixed : ∀ i,S * Q i = Q i) :
    Channel.paired S S * (∑ i,Channel.outer (Q i)) * Channel.paired S S =
      ∑ i,Channel.outer (Q i) := by
  simp only [Matrix.mul_sum,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => paired_guard_outer sectorHermitian (lineHermitian i) (fixed i)

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Conditional UniformCenter
open scoped Classical MatrixOrder ComplexOrder

variable {X A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] (U : Matrix X (A × B) ℂ) (T : Projective A I)

omit [DecidableEq X] in
theorem packet_span_guard (isometry : Uᴴ * U = 1) :
    Channel.paired (space U) (space U) * (∑ i,Channel.outer (packetLine U T i)) *
      Channel.paired (space U) (space U) = ∑ i,Channel.outer (packetLine U T i) := by
  apply paired_guard_sum (space U) (packetLine U T)
  · exact (space_positive U).isHermitian.eq
  · exact (packetLine_sectors U T isometry).adj
  · exact packetLine_guard U T isometry

end Holant.Pauli.Slot.Hilbert
