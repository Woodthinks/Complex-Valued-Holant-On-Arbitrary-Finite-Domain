import Holant.ClassicalRouteWidth
import Holant.ClassicalMirror
import Holant.ClassicalPhysicalSpread

/-!
# The two endpoint labels of a transfer

Tracing one of the physical wires in a folded transfer gives its
endpoint projection, with a positive dimension ratio at the input.
A shared classical register then displays the two labels together.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed ClassicalSum.Cycle
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Route

open Conditional Display Transition

variable {X α D I J A : Type} [Fintype X] [DecidableEq X] [Fintype α] [DecidableEq α]
  [Fintype D] [DecidableEq D] [Nonempty D] {G : Bundle α} {S : Set (Gate G D)}
  [Fintype I] [Fintype J] [Fintype A]
  {U : Placement α D X} {P Q M : Op X} {B : Map X X} {p : Prop}

omit [DecidableEq X] in
theorem folded_start (h : Step P Q M B p) : right (fold B) = P := imageId_step h

omit [DecidableEq X] in
theorem folded_finish (h : Step P Q M B p) :
    left (fold B) = (P.trace * Q.trace⁻¹) • Qᵀ := by
  by_cases hp : p
  · obtain ⟨N,hn,rfl⟩ := h.pure hp
    have he : P.trace = Q.trace := by rw [← hn.right,← hn.left,Matrix.trace_mul_comm]
    rw [he,mul_inv_cancel₀ h.finish.unit,one_smul,← hn.left]
    ext i j
    simp only [left,fold,C,conjugation,Matrix.of_apply,Matrix.transpose_apply,Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h.product hp]
  ext i j
  simp only [left,fold,Z,Matrix.of_apply,Matrix.smul_apply,Matrix.transpose_apply,trace,
    Matrix.diag_apply,smul_eq_mul,← Finset.sum_mul]
  ring

variable {W : Placement α D A} {E : I → Op A} {L : I → Map X X}

theorem together (H : Physical S) (h : Sectors E) (g : Available S W E U.dual U L) :
    (W.pair (U.pair U.dual)).Allows S
      (Register.control E (fun i => right (fold (L i)) ⊗ₖ left (fold (L i)))) := by
  have hh : (W.pair U.dual).Allows S (Register.control E (fun i => left (fold (L i)))) :=
    Slot.Spread.close g
  have hv := ((same W).parallel (Conditional.swap U U.dual)).move g
  rw [control_move] at hv
  have ht := Slot.Spread.close hv
  have he (i : I) : left ((fold (L i)).submatrix (Equiv.prodComm X X) (Equiv.prodComm X X)) =
      right (fold (L i)) := by ext x y; rfl
  simp only [he] at ht
  exact fiber H h ht hh

theorem table_gate (H : Physical S) (h : Sectors E) (g : Available S W E U.dual U L) :
    (U.pair U.dual).Allows S
      (∑ i, (E i).trace • (right (fold (L i)) ⊗ₖ left (fold (L i)))) := by
  have ht := ((Conditional.swap (U.pair U.dual) W).move (together H h g)).left
  refine Eq.mp (congrArg ((U.pair U.dual).Allows S) ?_) ht
  ext ⟨x,y⟩ ⟨u,v⟩
  simp only [left,Matrix.of_apply,Matrix.submatrix_apply,Equiv.prodComm_apply,
    Prod.swap_prod_mk,Register.control,Matrix.sum_apply,Matrix.smul_apply,Matrix.kronecker_apply,
    smul_eq_mul,trace,Matrix.diag_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

end Route

end Holant.Pauli

