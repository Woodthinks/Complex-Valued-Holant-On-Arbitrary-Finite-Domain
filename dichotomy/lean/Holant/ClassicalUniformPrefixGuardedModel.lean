import Holant.ClassicalUniformPrefixGuard
import Holant.ClassicalUniformPrefixDead

/-! A common gate for all guarded models, including vacant branches. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Slot.Hilbert UniformCenter
open scoped Classical MatrixOrder ComplexOrder

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype X] [DecidableEq X] [Fintype Y]

theorem span_positive (model : Option (Blocks X Y)) :
    (branchBlockSpan model).PosSemidef :=
  powerAt_pos (Matrix.posSemidef_self_mul_conjTranspose (network
    (Register.control (branchLine model) (branchLine model)))) 0

def guardedModel (sector : Op (X × X)) (model : Option (Blocks (X × X) Y)) :
    Op ((X × X) × (X × X)) :=
  guardedCenter sector (branchBlockSpan model) (span_positive model)

theorem guardedModel_dead (sector : Op (X × X)) (model : Option (Blocks (X × X) Y))
    (dead : branchBlockSpan model = 0) : guardedModel sector model = 0 :=
  (guarded_zero sector (span_positive model) dead).2

theorem controls_guardedModel (H : Physical S) (h : History S)
    (P : Placement C D X)
    (model : h.J → Option (Blocks (X × X) Y))
    (E : h.J → Op (X × X))
    (gate : h.Controls (Physical.matrices (Physical.matrices P))
      (fun z => branchBlockSpan (model z)))
    (available : h.Controls (Physical.matrices P) E)
    (adj : ∀ z,(E z)ᴴ = E z)
    (supports : ∀ z,branchBlockSpan (model z) = 0 ∨
      powerAt (oneSidedGuardGram_positive (E z) (branchBlockSpan (model z))) 0 =
        guardedRangeSupport (E z) (branchBlockSpan (model z))) :
    h.Controls (Physical.matrices (Physical.matrices P)) (fun z => guardedModel (E z) (model z)) := by
  apply controls_guarded_center_of_support H h P (fun z => branchBlockSpan (model z)) E
    (fun z => span_positive (model z)) gate available adj
  intro z
  rcases supports z with dead|live
  · exact (guarded_zero (E z) (span_positive (model z)) dead).1
  exact live

end Holant.Pauli.History
