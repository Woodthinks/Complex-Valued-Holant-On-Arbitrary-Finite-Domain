import Holant.ClassicalUniformCenterPauli
import Holant.ClassicalTerminalLineMarginal

/-! Conjugation by an actual packet line is diagonal on the whole
embedded slot, including a nontrivial spectator. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel UniformCenter
open scoped Classical Kronecker

variable {X A B I : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I] (U : Matrix X (A × B) ℂ) (T : Projective A I)

omit [Fintype X] [DecidableEq X] [DecidableEq A] [Nonempty A] [Nonempty B] in
theorem action_scalar (c : ℂ) (M : Op A) : Slot.action U (c • M) = c • Slot.action U M := by
  rw [Slot.action_apply,Slot.action_apply,Matrix.smul_kronecker,Channel.expand_scalar]

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem packet_action_conjugation (isometry : Uᴴ * U = 1) (a b : I) :
    Slot.action U (T.U a) * Slot.action U (T.U b) * (Slot.action U (T.U a))ᴴ =
      T.commutator a b • Slot.action U (T.U b) := by
  rw [Slot.action_star,Slot.action_mul isometry,Slot.action_mul isometry,
    conjugation_line T,action_scalar]

omit [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem packet_paired_line (isometry : Uᴴ * U = 1) (a b : I) :
    Channel.paired (Slot.action U (T.U a)) (Slot.action U (T.U a)) *
        packetLine U T b = T.commutator a b • packetLine U T b := by
  rw [packetLine_formula,Matrix.mul_smul,Channel.outer,Matrix.mul_vecMulVec,
    Channel.paired_action,packet_action_conjugation U T isometry]
  simp [map_smul,Matrix.smul_vecMulVec,smul_smul,mul_comm]

omit [Fintype X] [DecidableEq X] in
theorem network_outer (M : Op X) : Channel.network (Channel.outer M) = Channel.paired M M := rfl

omit [Fintype X] [DecidableEq X] in
theorem network_sum {J : Type} [Fintype J] (M : J → Op (X × X)) :
    Channel.network (∑ j,M j) = ∑ j,Channel.network (M j) := by
  ext a b
  simp [Channel.network,Matrix.sum_apply]

omit [Fintype X] [DecidableEq X] in
theorem network_smul (c : ℂ) (M : Op (X × X)) :
    Channel.network (c • M) = c • Channel.network M := rfl

omit [Nonempty B] in
omit [Fintype X] [DecidableEq X] in
theorem network_space : Channel.network (space U) = History.normalizer A B •
    ∑ i,Channel.paired (Slot.action U (T.U i)) (Slot.action U (T.U i)) := by
  rw [← packetLine_total U T,network_sum]
  simp only [packetLine_formula,network_smul,network_outer,Finset.smul_sum]

omit [DecidableEq X] [Nonempty B] in
theorem network_space_line (isometry : Uᴴ * U = 1) (b : I) :
    Channel.network (space U) * packetLine U T b =
      (History.normalizer A B * (if b = 0 then (Fintype.card I : ℂ) else 0)) •
        packetLine U T b := by
  rw [network_space U T,Matrix.smul_mul,Matrix.sum_mul]
  simp_rw [packet_paired_line U T isometry]
  rw [← Finset.sum_smul,commutator_sum T,smul_smul]

omit [DecidableEq X] in
theorem compressed_packet_conjugation (isometry : Uᴴ * U = 1) (a : I) :
    space U * Channel.paired (Slot.action U (T.U a)) (Slot.action U (T.U a)) * space U =
      ∑ b,T.commutator a b • packetLine U T b := by
  calc
    _ = (space U * Channel.paired (Slot.action U (T.U a)) (Slot.action U (T.U a))) *
        ∑ b,packetLine U T b :=
      congrArg (fun Z => (space U * Channel.paired (Slot.action U (T.U a))
        (Slot.action U (T.U a))) * Z) (packetLine_total U T).symm
    _ = ∑ b,space U * (Channel.paired (Slot.action U (T.U a))
        (Slot.action U (T.U a)) * packetLine U T b) := by
      rw [Matrix.mul_sum]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      rw [packet_paired_line U T isometry,Matrix.mul_smul,packetLine_guard U T isometry]

omit [DecidableEq X] in
/-- The sector-compressed realignment of the slot algebra is the
identity packet line, with explicit coefficient dim(slot)/dim(spectator). -/
theorem compressed_network_space (isometry : Uᴴ * U = 1) :
    space U * Channel.network (space U) * space U =
      (History.normalizer A B * (Fintype.card I : ℂ)) • packetLine U T 0 := by
  calc
    _ = (space U * Channel.network (space U)) * ∑ b,packetLine U T b :=
      congrArg (fun Z => (space U * Channel.network (space U)) * Z) (packetLine_total U T).symm
    _ = ∑ b,space U * (Channel.network (space U) * packetLine U T b) := by
      rw [Matrix.mul_sum]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [Finset.sum_eq_single 0]
      · rw [network_space_line U T isometry,ite_eq_left rfl,Matrix.mul_smul,packetLine_guard U T isometry]
      · intro b _ ne
        rw [network_space_line U T isometry,ite_eq_right ne,mul_zero,zero_smul,Matrix.mul_zero]
      · intro absent
        exact (absent (Finset.mem_univ 0)).elim

end Holant.Pauli.Slot.Hilbert
