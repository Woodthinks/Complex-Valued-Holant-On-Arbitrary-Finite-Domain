import Holant.ClassicalRegisteredTraceSlot
import Holant.MachineRouteJointReturn
import Holant.ChannelFlagCoordinate

/-! Native terminal models from a single integral pair of slot
coordinates. Both the reset and the pure case use the same slot. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl Chart.Transfer Oracle.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition
  Channel.Filtration.Controlled
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)]
  {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (Word A) K} {V : Matrix (Word A) D K}
  (h : Fits P Q canonicalSlot U V) (i : I)
  (unit : (Fintype.card (Rest A i) : K) ≠ 0) (dim : (Fintype.card (A i) : K) ≠ 0)

theorem Fits.mask (K : Type) [Field K] [DecidableEq D] (e : Word A ↪ D) :
    Fits (inc K e * (inc K e)ᵀ)
      (fun j => stack (inc K e) (inc K e)ᵀ * canonicalSlot j * stack (inc K e)ᵀ (inc K e))
      canonicalSlot (inc K e) (inc K e)ᵀ := ⟨rfl,inc_left e,fun _ => rfl⟩

include h unit dim in
theorem Fits.native_reset_slot : Nonempty (ClosedNativeReturn (Z (Q i) (Q i))) := by
  have inverse : splitDual i V * splitFrame i U = 1 := by
    change V.submatrix (Equiv.piSplitAt i A).symm (Equiv.refl D) *
      U.submatrix (Equiv.refl D) (Equiv.piSplitAt i A).symm = 1
    rw [Matrix.submatrix_mul_equiv,h.inverse,Matrix.submatrix_one_equiv]
  have one : Support (1 : Matrix (A i) (A i) K) :=
    ⟨Matrix.one_mul _,by rw [Matrix.trace_one]; exact dim⟩
  let r := h.routeSlot i unit
  have slot : Q i = r.bridge r 1 1 := by
    change Q i = r.U * C 1 1 * r.V
    rw [Pauli.Route.Coordinates.C_ident,Matrix.mul_one,r.project]
  rw [slot,h.routeSlot_loop i unit,reset_embedded _ _ inverse]
  exact ⟨ClosedNativeReturn.ofReset (splitFrame i U) (splitDual i V) inverse unit one⟩

variable {ν : Descent.Place K} {P₀ : Matrix (D × D) (D × D) ℂ}
  {s : SlotLift P₀ (A i)} {R : MapOn (D × D) K}

include dim in
theorem Fits.pure_specialization [Nonempty (A i)]
    (primal : Along ν s.U (h.routeSlot i unit).U)
    (dual : Along ν s.V (h.routeSlot i unit).V)
    (M N : Matrix (A i) (A i) ℂ) (right : M * N = 1) (left : N * M = 1)
    (read : Along ν (C (s.bridge s M N) (s.bridge s N M)) R) :
    Nonempty (ClosedNativeReturn R) := by
  obtain ⟨B,F,bf,fb,rfl⟩ := read.slot_conjugation primal dual right left
  exact ⟨(h.native_closed_slot i unit dim B F bf fb).choose⟩

include dim in
theorem Fits.reset_specialization
    (primal : Along ν s.U (h.routeSlot i unit).U)
    (dual : Along ν s.V (h.routeSlot i unit).V)
    (read : Along ν (Z P₀ P₀) R) :
    Nonempty (ClosedNativeReturn R) := by
  have lifted := primal.mul dual
  rw [s.project,(h.routeSlot i unit).project] at lifted
  have nz : (Q i).trace ≠ 0 := by
    rw [← (h.routeSlot i unit).project,Matrix.trace_mul_comm,(h.routeSlot i unit).inverse,
      Matrix.trace_one,Fintype.card_prod,Nat.cast_mul]
    exact mul_ne_zero dim dim
  rw [read.functional (lifted.transfer_reset lifted nz)]
  exact h.native_reset_slot i unit dim

end Holant.Oracle.Chart.JointFrame
