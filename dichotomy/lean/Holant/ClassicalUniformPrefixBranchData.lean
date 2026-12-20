import Holant.ClassicalUniformPrefixVacant
import Holant.ClassicalUniformPrefixJoint

/-! Extract the copies, the common span, and the zero-label law before
specializing the window. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Mixing Physical
open scoped Classical Kronecker MatrixOrder ComplexOrder

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (H : Physical S) (h : History S)
  (P : Placement C D X) (Q : Placement C D Y) (T : Placement C D Z)

omit [DecidableEq D] [Nonempty D] [DecidableEq Z] in
theorem span_zero_at (R : h.J → Op ((X × Y) × Z))
    (positive : ∀ z,(R z).PosSemidef)
    (model : h.J → Option (Blocks (X × X) (Y × Y)))
    (rho : ∀ j,branchRho (model j) = (trace (prefixFiltered h R positive j))⁻¹ •
        prefixFiltered h R positive j)
    (z : h.J) (vanish : R z = 0) : branchBlockSpan (model z) = 0 := by
  apply span_of_zero_rho
  rw [rho]
  have gone : prefixFiltered h R positive z = 0 := by
    have networkZero : network (R z) = 0 := by rw [vanish]; rfl
    let inv := powerAt (left_pos (positive z)) (-(1/2))
    have zero : filtered (R z) inv = 0 := by
      simp [filtered,networkZero,Channel.expand]
    exact congrArg (fun T => Matrix.submatrix T (Mixing.weave X X Y Y) (Mixing.weave X X Y Y))
      (support_zero (History.positivity _ inv) zero)
  rw [gone,smul_zero]

include H in
theorem controls_branchData (raw : h.J → Op ((X × Y) × Z))
    (gate : h.Controls ((P.pair Q).pair T) raw) :
    ∃ model : h.J → Option (Channel.Blocks (X × X) (Y × Y)),
      h.Controls ((Physical.matrices P).pair (Physical.matrices P))
        (fun j => Register.control (branchLine (model j)) (branchLine (model j))) ∧
      h.Controls (Physical.matrices (Physical.matrices P)) (fun j => branchBlockSpan (model j)) ∧
      (∀ j,raw j = 0 → branchBlockSpan (model j) = 0) ∧
      ∀ j,branchRho (model j) =
        (trace (prefixFiltered h (positivePart h raw) (positivePart_positive h raw) j))⁻¹ •
          prefixFiltered h (positivePart h raw) (positivePart_positive h raw) j := by
  have g := positivePart_gate H h ((P.pair Q).pair T) raw gate
  obtain ⟨model,detail⟩ :=
    controls_prefixBlockSpanWithCopy H h P Q T (positivePart h raw) (positivePart_positive h raw) g
  have rho := detail.2.2.2
  refine ⟨model,detail.1,detail.2.1,?_,rho⟩
  intro j dead
  exact span_zero_at h (positivePart h raw) (positivePart_positive h raw) model rho j
    ((positivePart_fixed h raw j (by rw [dead]; exact Matrix.PosSemidef.zero)).trans dead)

end Holant.Pauli.History
