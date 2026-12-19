import Holant.MachineFuseHistory
import Holant.ClassicalTensor

/-!
# Passing between normalized virtual copies and physical matrix lines

For a selected factor with spectator, every line projector differs
from the outer product of its action on the ambient matrix by the same
nonzero scalar. The equalities in either representation are equivalent.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.History
open Matrix Channel Mixing Physical Cook.Directed Slot Slot.Hilbert
open scoped Kronecker ComplexOrder
variable {C D X A B I : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {h : History S} {P : Placement C D X}
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype B] [DecidableEq B] [Nonempty B]
  [Fintype I] [AddCommGroup I]
  (U : Matrix X (A × B) ℂ) (T : Projective A I)

def normalizer (A B : Type) [Fintype A] [Fintype B] :=
  (Fintype.card A : ℂ)⁻¹ * (factor B * factor B)

omit [DecidableEq A] [DecidableEq B] in
theorem normalizer_live : normalizer A B ≠ 0 :=
  mul_ne_zero (inv_ne_zero (Splitting.card_ne (X := A))) (mul_ne_zero pos.ne' pos.ne')

omit [Nonempty A] [Nonempty B] in
theorem line_formula (i : I) : expand (lift U) (T.lineProjector i) =
    normalizer A B • outer (Slot.action U (T.U i)) := by
  rw [Projective.lineProjector,expand_scalar,outer,Channel.expand,Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul,← Matrix.star_mulVec,lift,Matrix.smul_mulVec,applied,
    star_smul,real]
  ext
  simp only [outer,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    normalizer]
  ring

omit [Nonempty A] [Nonempty B] in
theorem lifted_copy :
    expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector) =
      Register.control (fun i => normalizer A B • outer (Slot.action U (T.U i)))
        (fun i => normalizer A B • outer (Slot.action U (T.U i))) := by
  rw [← MatchedSpace.control_expand]
  simp only [line_formula]

theorem copied_iff :
    h.Has ((matrices P).pair (matrices P))
      (expand (lift U ⊗ₖ lift U) (Register.control T.lineProjector T.lineProjector)) ↔
      h.Copies P (fun i => Slot.action U (T.U i)) := by
  rw [lifted_copy]
  exact ⟨Copies.from_scalar normalizer_live,fun e => e.scale _⟩

end Holant.Pauli.History
