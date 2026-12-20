import Holant.ClassicalUniformPrefixDead
import Holant.ClassicalUniformPrefixConditioned

/-! Silence of the common test at a zero occupied ket. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (h : History S)

theorem prefix_zero_span (raw : h.J → Op ((X × Y) × Z))
    (z : h.J) (model : Option (Blocks (X × X) (Y × Y))) (dead : raw z = 0)
    (rho : branchRho model = (trace (prefixFiltered h (positivePart h raw)
        (positivePart_positive h raw) z))⁻¹ •
          prefixFiltered h (positivePart h raw) (positivePart_positive h raw) z) :
    branchBlockSpan model = 0 := by
  apply span_of_zero_rho
  rw [rho,prefixFiltered_zero h raw z dead,smul_zero]

theorem prefix_zero_span_at (raw : h.J → Op ((X × Y) × Z))
    (model : h.J → Option (Blocks (X × X) (Y × Y)))
    (rho : ∀ z,branchRho (model z) = (trace (prefixFiltered h (positivePart h raw)
        (positivePart_positive h raw) z))⁻¹ •
          prefixFiltered h (positivePart h raw) (positivePart_positive h raw) z)
    (z : h.J) (dead : raw z = 0) : branchBlockSpan (model z) = 0 :=
  prefix_zero_span h raw z (model z) dead (rho z)

end Holant.Pauli.History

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


omit [DecidableEq D] [Nonempty D] in
theorem conditioned_prefix_zero (j i : selection.Positions v) (s : Finset (selection.Positions v))
    (a : selection.LabelsAt v) (dead : selection.ketAt f v a = 0) :
    let grid := Slot.Array.grid (selection.grids v)
    Slot.Spread.triple (grid.gate {j}) (grid.gate s) (grid.gate {i})
        (family (selection.E v) a) (selection.conditionedKet v f a) = 0 := by
  have ket : selection.conditionedKet v f a = 0 := by
    rw [selection.conditionedKet_chart v f a,dead]
    simp [Channel.expand]
  have zero {X : Type} [Fintype X] [DecidableEq X] (F G H : Op (X × X))
      (E : Op X) : Slot.Spread.triple F G H E 0 = 0 := by
    simp [Slot.Spread.triple,Slot.Spread.carry,Slot.Spread.middle,Slot.Spread.join,Channel.left]
    rfl
  exact ket.symm ▸ zero _ _ _ _

end Holant.Pauli.Sites.Selection
