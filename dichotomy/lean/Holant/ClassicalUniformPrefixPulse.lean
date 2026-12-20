import Holant.ClassicalUniformPrefixActualPacket
import Holant.ClassicalUniformPrefixActualPaired
import Holant.ClassicalUniformPrefixActualDependent
import Holant.ClassicalUniformPrefixGuard
import Holant.ClassicalUniformPrefixAdvance

/-! A single branch classification for every actual common physical
experiment. Only the unpaired first change produces a packet. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.Sites.Selection
open Matrix Channel Cook.Directed Conditional Slot Change Assembly History Slot.Hilbert
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {B : (Σ v,I v) → Type} [∀ p,Fintype (B p)] [∀ p,Nonempty (B p)] [∀ p,DecidableEq (B p)]
  {N : Sites S I B} (selection : N.Selection) (H : Physical S) (v : V)
  (initial : selection.LabelsAt v) (packets : History S)
  (f : ∀ v,Config (Local I B v) → ℂ)

theorem prefix_guarded_pulse (a : selection.LabelsAt v) (b : packets.J)
    {j : selection.Positions v} {κ : ℂ} (ready : Ready (κ • selection.ketAt f v a))
    (window : Change.PrefixWindow ready j)
    (model : ((selection.history H v initial).join packets).J →
      Option (Blocks (Config (Local I B v) × Config (Local I B v))
        (Config (Local I B v) × Config (Local I B v))))
    (rho : let h := (selection.history H v initial).join packets
      let grid := Slot.Array.grid (selection.grids v)
      let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate window.s)
        (grid.gate {window.i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
      ∀ z,branchRho (model z) =
        (trace (prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) z))⁻¹ •
          prefixFiltered h (History.positivePart h raw) (History.positivePart_positive h raw) z)
    (copy : let h := (selection.history H v initial).join packets
      let P := arena (N.P v)
      h.Controls ((Physical.matrices P).pair (Physical.matrices P))
        (fun z => Register.control (branchLine (model z)) (branchLine (model z))))
    (positive : (branchBlockSpan (model (a,b))).PosSemidef) :

    let Uj := Slot.chart (selection.localChart v a) j
    GuardedPulse Uj (prefixComplete ready (j := j) (i := window.i) (s := window.s) = true)
      (branchBlockSpan (model (a,b))) positive := by
  have iso : (Slot.chart (selection.localChart v a) j)ᴴ * Slot.chart (selection.localChart v a) j = 1 :=
    Slot.chart_iso ((Slot.Array.grid (selection.grids v)).iso a) j
  by_cases nontrivial : 1 < ready.ranks.dim j
  · rcases ready.ranks.either j window.s window.outside with old|old
    · obtain ⟨K⟩ := prefixSupport_exists ready window.s
      rcases ready.ranks.either j (insert window.i window.s) window.valid with later|later
      · exact pulse_of_scalar iso (by rw [prefixComplete_remains ready nontrivial later]; decide)
          positive (selection.prefix_remains_scalar_shape H v initial packets f a b ready window K
            nontrivial old later model rho)
      by_cases pair : ready.ranks.independent j {window.i}
      · exact pulse_of_packet iso (prefixComplete_change ready nontrivial old later pair) positive
          (selection.prefix_change_packet_shape H v initial packets f a b ready window K
            nontrivial old pair later model rho copy)
      exact pulse_of_full iso (by rw [prefixComplete_pure_pair ready pair]; decide) positive
        (selection.prefix_paired_full_shape H v initial packets f a b ready window K
          nontrivial old later pair model rho)
    exact pulse_of_full iso (by rw [prefixComplete_already ready nontrivial old]; decide) positive
      (selection.prefix_already_full_shape H v initial packets f a b ready window old model rho)
  exact pulse_of_full iso (by rw [prefixComplete_trivial ready nontrivial]; decide) positive
    (selection.prefix_already_full_shape H v initial packets f a b ready window
      (ready.trivial_dependent window.outside nontrivial) model rho)

end Holant.Pauli.Sites.Selection
