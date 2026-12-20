import Holant.ClassicalUniformPrefixBranchData
import Holant.ClassicalUniformPrefixGuardedModel
import Holant.ClassicalUniformPrefixPulse
import Holant.ClassicalUniformPrefixStart
import Holant.ClassicalUniformPrefixVacant
import Holant.ClassicalUniformPrefixJoint
import Holant.ClassicalProbeModels

/-! A single physical gate for every label of a fixed prefix stage. -/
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


open UniformCenter

set_option maxHeartbeats 220000 in
theorem conditioned_prefix_stage (available : Available (N.P v) S (f v))
    (complete : selection.CompleteAt f) (j i : selection.Positions v)
    (s : Finset (selection.Positions v)) (ne : i ≠ j) (fresh : i ∉ s) (outside : j ∉ s) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    let X := Config (Local I B v)
    ∃ M : h.J → Op ((X × X) × (X × X)),
      h.Controls (Physical.matrices (Physical.matrices P)) M ∧
      ∀ (a : selection.LabelsAt v) (b : packets.J),
        (selection.ketAt f v a = 0 → M (a,b) = 0) ∧
        ∀ (κ : ℂ) (ready : Ready (κ • selection.ketAt f v a)),
          PrefixValue (Slot.chart (selection.localChart v a) j)
            (prefixComplete ready (j := j) (i := i) (s := s) = true) (M (a,b)) := by
  let h := (selection.history H v initial).join packets
  let P := arena (N.P v)
  let U := fun z : h.J => Slot.chart (selection.localChart v z.1) j
  let E := fun z : h.J => Slot.Hilbert.space (U z)
  let grid := Slot.Array.grid (selection.grids v)
  let raw := fun z : h.J => Slot.Spread.triple (grid.gate {j}) (grid.gate s)
      (grid.gate {i}) (family (selection.E v) z.1) (selection.conditionedKet v f z.1)
  have actual : h.Controls ((P.pair P).pair P) raw :=
    selection.conditioned_window_gate H v initial packets f available {j} s {i}
  obtain ⟨model,copy,gate,silent,rho⟩ := History.controls_branchData H h P P P raw actual
  let L := fun z : h.J => branchBlockSpan (model z)
  let M := fun z : h.J => guardedModel (E z) (model z)
  have vacant (a : selection.LabelsAt v) (b : packets.J) (dead : selection.ketAt f v a = 0) :
      L (a,b) = 0 := silent (a,b) (selection.conditioned_prefix_zero v f j i s a dead)
  have pulse (a : selection.LabelsAt v) (b : packets.J) (κ : ℂ)
      (ready : Ready (κ • selection.ketAt f v a)) :
      GuardedPulse (U (a,b)) (prefixComplete ready (j := j) (i := i) (s := s) = true)
        (L (a,b)) (span_positive (model (a,b))) := by
    let W : Change.PrefixWindow ready j := ⟨i,s,ne,fresh,outside⟩
    exact selection.prefix_guarded_pulse H v initial packets f a b ready W model rho copy (span_positive (model (a,b)))
  refine ⟨M,controls_guardedModel H h P model E gate
    (selection.conditioned_slot_space H v initial packets j)
    (fun z => (space_positive (U z)).isHermitian.eq) ?_,?_⟩
  · intro z
    obtain ⟨a,b⟩ := z
    by_cases dead : selection.ketAt f v a = 0
    · exact Or.inl (vacant a b dead)
    obtain ⟨κ,_,ready⟩ := complete v
    exact Or.inr (pulse a b (κ a) (ready a dead)).1
  intro a b
  exact ⟨fun dead => guardedModel_dead (E (a,b)) (model (a,b)) (vacant a b dead),
    fun κ ready => (pulse a b κ ready).2⟩

end Holant.Pauli.Sites.Selection
