import Holant.ClassicalUniformCenterComparison
import Holant.MachineFuseJoin
import Holant.MachineFuseChoices

/-! A packet recovered at one live visit determines the center on
every visit of that physical slot. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Slot.Hilbert
open Cook.Directed
open Matrix Channel ClassicalSum UniformCenter
open scoped Classical

variable {X A B G H : Type} [Fintype X] [DecidableEq X]
  [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype G] [AddCommGroup G] [Fintype H] [AddCommGroup H]
  (U : Matrix X (A × B) ℂ) (T : Projective A G) (V : Projective A H)

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {R : Bundle C} {S : Set (Gate R D)}
  {h k : History S} {P : Placement C D X}

theorem packet_center_eq_of_histories (phys : Physical S) (iso : Uᴴ * U = 1)
    (hg : h.Copies P (fun i => Slot.action U (T.U i)))
    (hh : k.Copies P (fun i => Slot.action U (V.U i))) :
    (∑ g,outer (packetLine U T g)) = ∑ t,outer (packetLine U V t) := by
  obtain ⟨e,coord⟩ := History.compatible phys T V iso hg hh
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro t _
  obtain ⟨c,_,eq⟩ := coord t
  have line := Projective.lineProjector_eq_of_multiple T V (e t) t c eq
  simp only [packetLine,line]

end Holant.Pauli.Slot.Hilbert
