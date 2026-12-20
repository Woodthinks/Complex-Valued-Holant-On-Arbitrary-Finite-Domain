import Holant.ClassicalSectorPartialInverse
import Holant.ClassicalHistoryDependentLines

/-! Normalize all nonzero history branches by their traces in one physical
gate; a zero branch remains zero. -/
set_option autoImplicit false
noncomputable section

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {C D X : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X]
  {G : Bundle C} {S : Set (Gate G D)} {Q : Placement C D X}
  (H : Physical S) (h : History S) (W : h.J → Op X)

include H in
theorem normalize_branches (positive : ∀ j,(W j).PosSemidef)
    (gate : (h.P.pair Q).Allows S (Register.control h.E W)) :
    (h.P.pair Q).Allows S (Register.control h.E (fun j => (trace (W j))⁻¹ • W j)) := by
  have nonnegative (j : h.J) : 0 ≤ trace (W j) := (positive j).trace_nonneg
  have traced : h.P.Allows S (diag h.E (fun j => trace (W j))) := by
    have available := gate.left
    simpa [Register.control,Display.diag,left_sum,left_tensor] using available
  have inverse : h.P.Allows S (diag h.E (fun j => (trace (W j))⁻¹)) := by
    rw [← diag_inv_nonnegative h.code.sectors nonnegative]
    exact H.supported_power (diag_pos h.code.sectors nonnegative) traced (-1)
  have identity : Q.Allows S 1 := Placement.allows_one H.identity H.ports
  have prepared := (inverse.pair identity).mul gate
  have first : diag h.E (fun j => (trace (W j))⁻¹) ⊗ₖ (1 : Op X) =
      Register.control h.E (fun j => (trace (W j))⁻¹ • (1 : Op X)) := by
    ext ⟨a,x⟩ ⟨b,y⟩
    simp only [Display.diag,Register.control,Matrix.sum_apply,Matrix.kronecker_apply,
      Matrix.smul_apply,smul_eq_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [first,h.code.sectors.mul] at prepared
  simpa [Matrix.smul_mul] using prepared

end Holant.Pauli.History

namespace Holant.Channel.Blocks
open Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem trace_normalize (B : Blocks X Y) (W : Op (X × Y)) (c : ℂ)
    (eq : B.rho = c • W) : (trace W)⁻¹ • W = B.rho := by
  have traceEq : c * trace W = 1 := by
    have e := congrArg trace eq
    simpa [B.rho_trace,Matrix.trace_smul,smul_eq_mul] using e.symm
  have nonzero : trace W ≠ 0 := by
    intro zero
    rw [zero,mul_zero] at traceEq
    exact zero_ne_one traceEq
  have scalar : c = (trace W)⁻¹ := by
    calc
      c = c * (trace W * (trace W)⁻¹) := by rw [mul_inv_cancel₀ nonzero,mul_one]
      _ = (c * trace W) * (trace W)⁻¹ := by ring
      _ = (trace W)⁻¹ := by rw [traceEq,one_mul]
  rw [← scalar,← eq]

end Holant.Channel.Blocks

namespace Holant.Pauli.History
open Matrix Channel Cook.Directed Conditional Display
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {C D X Y : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {G : Bundle C} {S : Set (Gate G D)} {Q : Placement C D X} {R : Placement C D Y}
  (H : Physical S) (h : History S) (W : h.J → Op (X × Y))

include H in
theorem normalized_branch_models (positive : ∀ j,(W j).PosSemidef)
    (gate : (h.P.pair (Q.pair R)).Allows S (Register.control h.E W))
    (models : ∀ j,W j = 0 ∨ ∃ (c : ℂ) (B : Channel.Blocks X Y),c ≠ 0 ∧ B.rho = c • W j) :
    (h.P.pair (Q.pair R)).Allows S (Register.control h.E (fun j => (trace (W j))⁻¹ • W j)) ∧
      ∀ j,(trace (W j))⁻¹ • W j = 0 ∨ ∃ B : Channel.Blocks X Y,
        (trace (W j))⁻¹ • W j = B.rho := by
  refine ⟨normalize_branches H h W positive gate,fun j => ?_⟩
  rcases models j with zero|⟨c,B,_,eq⟩
  · left
    simp [zero]
  · exact .inr ⟨B,B.trace_normalize (W j) c eq⟩

end Holant.Pauli.History
