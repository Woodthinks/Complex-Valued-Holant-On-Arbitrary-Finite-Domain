import Holant.ClassicalUniformPrefixLineEmbedding
import Holant.ClassicalUniformPrefixSingletonShape
import Holant.ClassicalControlledTriple
import Holant.ClassicalLiftGate

/-! A scalar slot center on precisely the occupied branches. The trace
of the ket density supplies the mask before taking the support power. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Channel.Register Cook.Directed
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Bundle C} {S : Set (Gate G D)} (H : Physical S) (h : History S)
  {P : Placement C D X} {Q : Placement C D Y}

include H in
theorem controls_outer {M : h.J → Op X} (gate : h.Controls P M) :
    h.Controls (Physical.matrices P) (fun z => Channel.outer (M z)) := by
  have one : (Physical.matrices P).Allows S (1 : Op (X × X)) :=
    Placement.allows_one H.identity H.ports
  have pair := controls_pair H h gate (controls_adjoint H h P gate)
  have available := controls_reverse h P P (controls_mul h pair
    (controls_constant H h (P.pair P) one.turn))
  have eq (z : h.J) : reverseLast ((M z ⊗ₖ (M z)ᴴ) * shuffle 1) = Channel.outer (M z) := by
    rw [← undo_shuffle]
    simpa only [shuffle_outer] using unshuffle_shuffle (Channel.outer (M z))
  simp only [eq] at available
  exact available

include H in
theorem controls_masked_line {M : h.J → Op X} {R : h.J → Op Y}
    (gate : h.Controls P M) (mask : h.Controls Q R) :
    h.Controls (Physical.matrices P) (fun z => if trace (R z) = 0 then 0 else Route.line (pack (M z))) := by
  let L := fun z => trace (R z) • M z
  have weighted : h.Controls P L := by
    have a := controls_left h (controls_pair H h gate mask)
    simpa only [left_tensor] using a
  have result := controls_power H h (Physical.matrices P) (fun z => Channel.outer (L z))
    (fun z => Matrix.posSemidef_vecMulVec_self_star _) (controls_outer H h weighted) 0
  change h.Controls (Physical.matrices P) (fun z => Route.line (pack (L z))) at result
  have eq (z : h.J) : Route.line (pack (L z)) =
      if trace (R z) = 0 then 0 else Route.line (pack (M z)) := by
    by_cases dead : trace (R z) = 0
    · simp [L,dead,Route.line_zero]
    rw [ite_eq_right dead]
    exact Route.line_smul (pack (M z)) dead
  simp only [eq] at result
  exact result

end Holant.Pauli.History
