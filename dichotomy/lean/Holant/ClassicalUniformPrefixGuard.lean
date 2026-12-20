import Holant.ClassicalUniformPrefixValue
import Holant.ClassicalUniformCenterGuardedPacket
import Holant.ClassicalUniformCenterGuardedScalar
import Holant.ClassicalUniformCenterFullUnits

/-! Each of the three possible KMS block spans admits the same
one-sided support implementation of the guarded center. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Conditional UniformCenter History
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  {U : Matrix X (A × B) ℂ} {M N : Op ((X × X) × (X × X))} {p q r : Prop}


def GuardedPulse (U : Matrix X (A × B) ℂ) (p : Prop)
    (M : Op ((X × X) × (X × X))) (positive : M.PosSemidef) : Prop :=
  powerAt (oneSidedGuardGram_positive (space U) M) 0 = guardedRangeSupport (space U) M ∧
    PrefixValue U p (guardedCenter (space U) M positive)

theorem pulse_of_scalar (iso : Uᴴ * U = 1) (no : ¬p) (positive : M.PosSemidef)
    (eq : M = outer (identityLine U)) : GuardedPulse U p M positive := by
  subst M
  exact ⟨scalar_input_guard_supports_agree U iso,prefix_scalar no (guarded_scalar_input_center U iso)⟩

theorem pulse_of_full (iso : Uᴴ * U = 1) (no : ¬p) (positive : M.PosSemidef)
    (eq : M = scalarSlotCenter U) : GuardedPulse U p M positive := by
  subst M
  exact ⟨guarded_full_supports_explicit U iso,prefix_scalar no (guarded_full_center_explicit U iso)⟩

theorem pulse_of_packet (iso : Uᴴ * U = 1) (yes : p) (positive : M.PosSemidef)
    (eq : ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (T : Projective A (Fin n)),
      M = ∑ i,outer (packetLine U T i)) : GuardedPulse U p M positive := by
  obtain ⟨n,group,T,e⟩ := eq
  let _ : AddCommGroup (Fin n) := group
  subst M
  exact ⟨packet_guard_supports_agree U T iso,prefix_packet yes T (guarded_packet_center U T iso)⟩

end Holant.Pauli.Slot.Hilbert
