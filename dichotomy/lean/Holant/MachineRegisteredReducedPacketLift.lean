import Holant.MachineRegisteredPacketBasis
import Holant.MachineRegisteredPacketLetters
import Holant.MachineRegisteredPacketRead

/-! Recover a full matrix alphabet over the place while retaining
the exact reduced projector at every projective letter. -/
set_option autoImplicit false
set_option maxHeartbeats 630000
noncomputable section

namespace Holant.Pauli.Projective
open Matrix Channel Oracle.Chart Oracle.Chart.Transfer
open scoped Classical

variable {X G K : Type} [Fintype X] [DecidableEq X]
  [Fintype G] [AddCommGroup G] [Field K]
  (T : Projective X G) (ν : Descent.Place K) {C C' : Op X}
  {P : G → Matrix (X × X) (X × X) K}

theorem reduced_packet (right : C * C' = 1) (left : C' * C = 1)
    (unitDim : (Fintype.card X : K) ≠ 0)
    (lines : ∀ a,Along ν (T.changed C C' a) (P a)) :
    ∃ R : ReducedPacket T ν C,∀ a,Seed.projector ((R.U a).map ν.reduce)
      ((R.V a).map ν.reduce) = P a := by
  have : Nonempty X := by
    by_contra emp
    have := not_nonempty_iff.mp emp
    exact unitDim (by rw [Fintype.card_eq_zero, Nat.cast_zero])
  choose U V eq inv lead using T.packet_letter ν right left lines
  have inverse (a : G) : (V a).map ν.reduce * (U a).map ν.reduce = 1 := by
    rw [← Matrix.map_mul,inv]
    exact map_one (ν.reduce.mapMatrix (m := X))
  obtain ⟨span,distinct⟩ := T.residue_trace_basis
    (fun a => (U a).map ν.reduce) (fun a => (V a).map ν.reduce) inverse unitDim
    (T.packet_trace ν right left U V inv lead)
  exact ⟨⟨U,V,(eq 0 rfl).1,(eq 0 rfl).2,inv,lead,span,distinct⟩,
    fun a => T.packet_read ν right left unitDim lines a _ _ (inv a) (lead a)⟩

end Holant.Pauli.Projective
