import Holant.ClassicalUniformCenterPacketCorner
import Holant.ClassicalUniformCenterScalarFold

/-! A prefix fold sees at most one active packet. No packet basis is
chosen on any of the other stages. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.Slot.Hilbert
open Matrix Channel Conditional UniformCenter History
open scoped Classical MatrixOrder ComplexOrder

variable {X A B : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  {U : Matrix X (A × B) ℂ} {M N : Op ((X × X) × (X × X))} {p q r : Prop}


def PrefixValue (U : Matrix X (A × B) ℂ) (p : Prop) (M : Op ((X × X) × (X × X))) : Prop :=
  (p → ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (T : Projective A (Fin n)),
    M = ∑ i,outer (packetLine U T i)) ∧ (¬p → M = scalarSlotCenter U)

omit [Fintype X] [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem prefix_scalar (no : ¬p) (eq : M = scalarSlotCenter U) : PrefixValue U p M :=
  ⟨fun yes => (no yes).elim,fun _ => eq⟩

omit [Fintype X] [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem prefix_packet (yes : p) {n : ℕ} [AddCommGroup (Fin n)] (T : Projective A (Fin n))
    (eq : M = ∑ i,outer (packetLine U T i)) : PrefixValue U p M :=
  ⟨fun _ => ⟨n,inferInstance,T,eq⟩,fun no => (no yes).elim⟩

omit [DecidableEq X] in
theorem PrefixValue.positive (value : PrefixValue U p M) (iso : Uᴴ * U = 1) : M.PosSemidef := by
  by_cases yes : p
  · obtain ⟨n,group,T,eq⟩ := value.1 yes
    let _ : AddCommGroup (Fin n) := group
    rw [eq]
    exact (packetLine_sectors U T iso).outer_span_positive (packetLine_trace U T iso)
  rw [value.2 yes]
  exact scalarSlotCenter_positive U

omit [Fintype X] [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem PrefixValue.transfer (value : PrefixValue U p M) (eq : q ↔ p) : PrefixValue U q M :=
  ⟨fun yes => value.1 (eq.mp yes),fun no => value.2 (no ∘ eq.mpr)⟩

omit [DecidableEq X] [Nonempty B] in
theorem prefix_scalar_eq {n : ℕ} [AddCommGroup (Fin n)] (T : Projective A (Fin n))
    (iso : Uᴴ * U = 1) :
    scalarSlotCenter U = cornerState (packetLine U T) (Fintype.card (Fin n) : ℂ)⁻¹ false := by
  rw [packet_center_scalar U T iso]
  simp [scalarSlotCenter,Fintype.card_prod,pow_two]

theorem PrefixValue.multiply (first : PrefixValue U p M) (second : PrefixValue U q N)
    (iso : Uᴴ * U = 1) (update : r ↔ p ∨ q) (unique : p → ¬q) :
    PrefixValue U r (productRange M N) := by
  by_cases before : p
  · obtain ⟨n,group,T,eq⟩ := first.1 before
    let _ : AddCommGroup (Fin n) := group
    apply prefix_packet (update.mpr (.inl before)) T
    rw [eq,second.2 (unique before),prefix_scalar_eq T iso]
    exact packet_center_product U T iso true false
  rw [first.2 before]
  by_cases now : q
  · obtain ⟨n,group,T,eq⟩ := second.1 now
    let _ : AddCommGroup (Fin n) := group
    apply prefix_packet (update.mpr (.inr now)) T
    rw [eq,prefix_scalar_eq T iso]
    exact packet_center_product U T iso false true
  apply prefix_scalar (fun h => (update.mp h).elim before now)
  rw [second.2 now,scalarSlotCenter_product U iso]

end Holant.Pauli.Slot.Hilbert
