import Holant.ClassicalUniformCenterLineCopy

/-! A single line-copy gate can carry a complete packet on registered
branches and one identity line on scalar branches. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.UniformCenter
open Matrix Channel
open scoped Classical

def LineIndex (complete : Bool) (I : Type) : Type := if complete then I else Unit

instance lineIndexFintype {I : Type} [Fintype I] (complete : Bool) : Fintype (LineIndex complete I) := by
  cases complete <;> dsimp [LineIndex] <;> infer_instance

def selectedLine {X I : Type} (complete : Bool) (packet : I → Op X) (identity : Op X) :
    LineIndex complete I → Op X := by
  cases complete
  · exact fun _ => identity
  · exact packet

theorem selectedLine_span {X I : Type} [Fintype X] [Fintype I]
    (complete : Bool) (packet : I → Op X) (identity : Op X) :
    (∑ i,Channel.outer (selectedLine complete packet identity i)) =
      if complete then ∑ i,Channel.outer (packet i) else Channel.outer identity := by
  cases complete
  · change (∑ _ : Unit,Channel.outer identity) = Channel.outer identity
    exact Fintype.sum_unique _
  · rfl

end Holant.Pauli.UniformCenter

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed UniformCenter
open scoped Classical

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  (P : Placement C D X) {I : h.J → Type} [∀ j,Fintype (I j)]
  (complete : h.J → Bool) (packet : ∀ j,I j → Op (X × X))
  (identity : h.J → Op (X × X))

omit [DecidableEq D] [Nonempty D] in
theorem controls_selected_line_copy
    (packetRank : ∀ j i,∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      packet j i = c • Matrix.vecMulVec v (star v))
    (identityRank : ∀ j,∃ (v : (X × X) → ℂ) (c : ℂ),star c = c ∧
      identity j = c • Matrix.vecMulVec v (star v))
    (available : h.Controls (Physical.matrices (Physical.matrices P)) (fun j =>
      if complete j then ∑ i,Channel.outer (packet j i) else Channel.outer (identity j))) :
    h.Controls ((Physical.matrices P).pair (Physical.matrices P)) (fun j =>
      Register.control (selectedLine (complete j) (packet j) (identity j))
        (selectedLine (complete j) (packet j) (identity j))) := by
  let Q := fun j => selectedLine (complete j) (packet j) (identity j)
  have gate : h.Controls (Physical.matrices (Physical.matrices P))
      (fun j => ∑ i,Channel.outer (Q j i)) := by
    simpa only [Q,selectedLine_span] using available
  apply controls_copy_from_line_span h P Q ?_ gate
  intro j
  unfold Q
  generalize complete j = flag
  cases flag
  · exact fun _ => identityRank j
  · exact packetRank j

end Holant.Pauli.History
