import Holant.ClassicalHistoryIncidence
import Holant.ClassicalUniformCenterLineCopy

/-! The physical copy obtained at a first change also supplies the
complete Pauli center, by reversing the second matrix wire. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed UniformCenter Slot.Hilbert
open scoped Classical Kronecker

variable {C D X A B : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) (U : Matrix X (A × B) ℂ)

omit [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Nonempty A] [Nonempty B] in
theorem registered_center (registered : h.Registered P U) :
    ∃ (n : ℕ) (_ : AddCommGroup (Fin n)) (T : Projective A (Fin n)),
      n = Fintype.card A ^ 2 ∧
      h.Has (Physical.matrices (Physical.matrices P))
        (∑ i,Channel.outer (packetLine U T i)) := by
  obtain ⟨n,group,T,size,copy⟩ := registered
  let _ : AddCommGroup (Fin n) := group
  rw [← MatchedSpace.control_expand] at copy
  have copied : h.Has ((Physical.matrices P).pair (Physical.matrices P))
      (Register.control (packetLine U T) (packetLine U T)) := by
    exact copy
  have reversed := copied.reverse
  have reverseEq : Register.reverseLast (Register.control (packetLine U T) (packetLine U T)) =
      ∑ i,Channel.outer (packetLine U T i) := by
    have first := reverse_outer_lines (packetLine U T) (packetLine_rankOne U T)
    have twice (M : Op ((X × X) × (X × X))) :
        Register.reverseLast (Register.reverseLast M) = M := by
      ext ⟨a,b⟩ ⟨c,d⟩
      rfl
    exact (congrArg Register.reverseLast first).symm.trans (twice _)
  rw [reverseEq] at reversed
  exact ⟨n,group,T,size,reversed⟩

end Holant.Pauli.History
