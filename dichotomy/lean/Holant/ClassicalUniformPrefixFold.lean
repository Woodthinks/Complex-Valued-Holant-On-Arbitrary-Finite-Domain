import Holant.ClassicalUniformPrefixStage
import Holant.ClassicalUniformPrefixLive

/-! Induction over the spectator positions constructs a single controlled
packet on each nontrivial unpaired branch. The same order is used by
every label of the input history. -/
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


theorem conditioned_prefix_fold (available : Available (N.P v) S (f v))
    (complete : selection.CompleteAt f) (j : selection.Positions v)
    (s : Finset (selection.Positions v)) (outside : j ∉ s) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    let X := Config (Local I B v)
    ∃ M : h.J → Op ((X × X) × (X × X)),
      h.Controls (Physical.matrices (Physical.matrices P)) M ∧
      ∀ (a : selection.LabelsAt v) (b : packets.J),
        (selection.ketAt f v a = 0 → M (a,b) = 0) ∧
        ∀ (κ : ℂ) (ready : Ready (κ • selection.ketAt f v a)),
          PrefixValue (Slot.chart (selection.localChart v a) j) (ready.prefixSeen j s) (M (a,b)) := by
  let h := (selection.history H v initial).join packets
  let P := arena (N.P v)
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨_,selection.conditioned_empty_center H v initial packets f available j,?_⟩
      intro a b
      constructor
      · intro dead
        exact ite_eq_left dead
      intro κ ready
      have active : selection.ketAt f v a ≠ 0 := fun e => ready_live ready (by rw [e,smul_zero])
      exact prefix_scalar (ready.prefix_start j) (ite_eq_right active)
  | @insert i s fresh ih =>
      have ne : i ≠ j := fun e => outside (Finset.mem_insert.mpr (.inl e.symm))
      have missed : j ∉ s := fun z => outside (Finset.mem_insert_of_mem z)
      obtain ⟨L,first,old⟩ := ih missed
      obtain ⟨R,second,stage⟩ :=
        selection.conditioned_prefix_stage H v initial packets f available complete j i s ne fresh missed
      refine ⟨_,controls_productRange H h (Physical.matrices P) L R first second,?_⟩
      intro a b
      constructor
      · intro dead
        rw [(old a b).1 dead,(stage a b).1 dead,UniformCenter.productRange_zero_zero]
      intro κ ready
      have iso : (Slot.chart (selection.localChart v a) j)ᴴ * Slot.chart (selection.localChart v a) j = 1 :=
        Slot.chart_iso ((Slot.Array.grid (selection.grids v)).iso a) j
      have update := ready.prefix_advance outside ne
      exact ((old a b).2 κ ready).multiply ((stage a b).2 κ ready) iso update.1 update.2

theorem conditioned_prefix_center (available : Available (N.P v) S (f v))
    (complete : selection.CompleteAt f) (j : selection.Positions v) :
    let h := (selection.history H v initial).join packets
    let P := arena (N.P v)
    let X := Config (Local I B v)
    ∃ M : h.J → Op ((X × X) × (X × X)),
      (∀ z,(M z).PosSemidef) ∧ h.Controls (Physical.matrices (Physical.matrices P)) M ∧
      ∀ (a : selection.LabelsAt v) (b : packets.J),
        (selection.ketAt f v a = 0 → M (a,b) = 0) ∧
        ∀ (κ : ℂ) (ready : Ready (κ • selection.ketAt f v a)),
          PrefixValue (Slot.chart (selection.localChart v a) j) (ready.unpairedSlot j) (M (a,b)) := by
  obtain ⟨M,gate,rows⟩ := selection.conditioned_prefix_fold H v initial packets f available complete
    j ({j} : Finset (selection.Positions v))ᶜ (by simp)
  refine ⟨M,?_,gate,fun a b => ⟨(rows a b).1,fun κ ready =>
    ((rows a b).2 κ ready).transfer (ready.prefix_end j).symm⟩⟩
  rintro ⟨a,b⟩
  by_cases dead : selection.ketAt f v a = 0
  · rw [(rows a b).1 dead]
    exact Matrix.PosSemidef.zero
  obtain ⟨κ,_,ready⟩ := complete v
  let grid := Slot.Array.grid (selection.grids v)
  have iso := @Slot.chart_iso _ _ _ _ _ _ (grid.eq a) (grid.live a) _ (grid.iso a) j
  exact ((rows a b).2 (κ a) (ready a dead)).positive iso

end Holant.Pauli.Sites.Selection
