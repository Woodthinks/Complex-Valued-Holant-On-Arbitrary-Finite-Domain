import Holant.ClassicalUniformPrefixControlledSpan
import Holant.ClassicalUniformCenterGuardedRPR

/-! The common prefix experiment has zero output on the unoccupied
local labels, through both support powers and the guarded center. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel UniformCenter Cook.Directed
open scoped Classical MatrixOrder ComplexOrder

variable {C D X Y Z : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Z]
  {base : Cook.Directed.Bundle C} {S : Set (Gate base D)} (h : History S)

theorem support_zero {R : Op X} (positive : R.PosSemidef) (zero : R = 0) :
    powerAt positive 0 = 0 := by
  have support : SupportOf R 0 := ⟨by simp,by simp [zero],fun _ _ => by simp⟩
  exact (support.eq_powerAt positive).symm

theorem prefixFiltered_zero (raw : h.J → Op ((X × Y) × Z))
    (z : h.J) (dead : raw z = 0) :
    prefixFiltered h (positivePart h raw) (positivePart_positive h raw) z = 0 := by
  have vanish : positivePart h raw z = 0 :=
    (positivePart_fixed h raw z (by rw [dead]; exact Matrix.PosSemidef.zero)).trans dead
  have networkZero : network (positivePart h raw z) = 0 := by rw [vanish]; rfl
  let inv := powerAt (left_pos (positivePart_positive h raw z)) (-(1/2))
  have zero : filtered (positivePart h raw z) inv = 0 := by
    simp [filtered,networkZero,Channel.expand]
  exact congrArg (fun T => Matrix.submatrix T (Mixing.weave X X Y Y) (Mixing.weave X X Y Y))
    (support_zero (History.positivity _ inv) zero)

omit [DecidableEq Y] in
theorem span_of_zero_rho (model : Option (Blocks X Y)) (zero : branchRho model = 0) :
    branchBlockSpan model = 0 := by
  cases model with
  | some M =>
      change M.rho = 0 at zero
      have t := M.rho_trace
      rw [zero,Matrix.trace_zero] at t
      exact (zero_ne_one t).elim
  | none =>
      apply support_zero
      have noCopy : Register.control
          (branchLine (none : Option (Blocks X Y))) (branchLine (none : Option (Blocks X Y))) = 0 := by
        unfold Register.control
        exact Finset.sum_eq_zero fun i _ => Fin.elim0 i
      rw [noCopy]
      have noNetwork : network (0 : Op (X × X)) = 0 := rfl
      simp [noNetwork]

theorem guarded_zero (sector : Op (X × X)) {M : Op ((X × X) × (X × X))}
    (positive : M.PosSemidef) (dead : M = 0) :
    powerAt (oneSidedGuardGram_positive sector M) 0 = guardedRangeSupport sector M ∧
    guardedCenter sector M positive = 0 := by
  subst M
  have zero : rearrange (0 : Op ((X × X) × (X × X))) = 0 := rfl
  constructor
  · apply guardSupports_eq_of_scalar sector _ one_ne_zero
    simp [oneSidedGuardGram,rangeGram,zero,guardedRangeGram,guardedRearrange]
  · apply support_zero
    simp [guardedCenterGram]

end Holant.Pauli.History
