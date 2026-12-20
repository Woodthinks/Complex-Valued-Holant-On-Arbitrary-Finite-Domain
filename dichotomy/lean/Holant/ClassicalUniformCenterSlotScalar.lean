import Holant.ClassicalUniformCenterWeaveOuter
import Holant.ClassicalUniformCenterSlotEigen
import Holant.ClassicalTerminalPacketIdentity

/-! On a proper block, the guarded scalar-center weave gives exactly
the physical identity line, with its spectator coefficient explicit. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical Kronecker

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem guarded_weave_outer_of (S M : Op (X × X)) (hermitian : Sᴴ = S) :
    Channel.paired S S * lineWeave (Channel.outer M) * Channel.paired S S =
      Channel.outer (S * Channel.network M * S) := by
  have adj (v : ((X × X) × (X × X)) → ℂ) :
      star v ᵥ* Channel.paired S S = star (Channel.paired S S *ᵥ v) := by
    rw [Matrix.star_mulVec,Channel.paired_star,hermitian]
  rw [lineWeave_outer_network]
  simp only [Channel.outer,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,adj,
    Channel.paired_action,hermitian]

omit [DecidableEq X] in
theorem guarded_weave_outer (S : Op (X × X)) (hermitian : Sᴴ = S) :
    Channel.paired S S * lineWeave (Channel.outer S) * Channel.paired S S =
      Channel.outer (S * Channel.network S * S) :=
  guarded_weave_outer_of S S hermitian

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {X A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] (U : Matrix X (A × B) ℂ) (T : Projective A I)

def scalarWeaveWeight : ℂ :=
  (Fintype.card I : ℂ)⁻¹ *
    ((History.normalizer A B * (Fintype.card I : ℂ)) *
      star (History.normalizer A B * (Fintype.card I : ℂ)))

omit [DecidableEq A] [DecidableEq B] in
theorem scalarWeaveWeight_ne : scalarWeaveWeight (A := A) (B := B) (I := I) ≠ 0 := by
  let _ : Nonempty I := ⟨0⟩
  have cardLive : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have coefficient : History.normalizer A B * (Fintype.card I : ℂ) ≠ 0 :=
    mul_ne_zero (packet_normalizer_positive (A := A) (B := B)).ne' cardLive
  exact mul_ne_zero (inv_ne_zero cardLive) (mul_ne_zero coefficient (star_ne_zero.mpr coefficient))

omit [DecidableEq X] in
theorem guarded_scalar_packet (isometry : Uᴴ * U = 1) :
    Channel.paired (space U) (space U) *
        lineWeave ((Fintype.card I : ℂ)⁻¹ • Channel.outer (space U)) *
        Channel.paired (space U) (space U) =
      scalarWeaveWeight (A := A) (B := B) (I := I) • Channel.outer (packetLine U T 0) := by
  rw [lineWeave_smul,Matrix.mul_smul,Matrix.smul_mul,
    guarded_weave_outer (space U) (space_positive U).isHermitian.eq,
    compressed_network_space U T isometry,UniformCenter.outer_smul,smul_smul]
  rfl

def completeWeaveWeight : ℂ :=
  (History.normalizer A B * star (History.normalizer A B)) * (Fintype.card I : ℂ)

omit [DecidableEq A] [DecidableEq B] in
theorem completeWeaveWeight_ne : completeWeaveWeight (A := A) (B := B) (I := I) ≠ 0 := by
  let _ : Nonempty I := ⟨0⟩
  have normal : History.normalizer A B ≠ 0 := (packet_normalizer_positive (A := A) (B := B)).ne'
  exact mul_ne_zero (mul_ne_zero normal (star_ne_zero.mpr normal))
    (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

omit [DecidableEq A] [Nonempty A] [DecidableEq B] [Nonempty B] in
theorem scalarWeaveWeight_eq_complete :
    scalarWeaveWeight (A := A) (B := B) (I := I) =
      completeWeaveWeight (A := A) (B := B) (I := I) := by
  let _ : Nonempty I := ⟨0⟩
  have cardLive : (Fintype.card I : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold scalarWeaveWeight completeWeaveWeight
  simp only [star_mul,star_natCast]
  field_simp

omit [DecidableEq X] in
theorem guarded_complete_packet (isometry : Uᴴ * U = 1) :
    Channel.paired (space U) (space U) *
        lineWeave (∑ i,Channel.outer (packetLine U T i)) *
        Channel.paired (space U) (space U) =
      completeWeaveWeight (A := A) (B := B) (I := I) •
        ∑ i,Channel.outer (packetLine U T i) := by
  rw [lineWeave_sum,Matrix.mul_sum,Matrix.sum_mul]
  have term (i : I) : Channel.paired (space U) (space U) *
      lineWeave (Channel.outer (packetLine U T i)) * Channel.paired (space U) (space U) =
      (History.normalizer A B * star (History.normalizer A B)) •
        Channel.outer (∑ j,T.commutator i j • packetLine U T j) := by
    rw [guarded_weave_outer_of (space U) (packetLine U T i) (space_positive U).isHermitian.eq,
      packetLine_formula,network_smul,network_outer,Matrix.mul_smul,Matrix.smul_mul,
      compressed_packet_conjugation U T isometry,UniformCenter.outer_smul]
  simp_rw [term]
  rw [← Finset.smul_sum,character_outer_sum T,smul_smul]
  rfl

end Holant.Pauli.Slot.Hilbert
