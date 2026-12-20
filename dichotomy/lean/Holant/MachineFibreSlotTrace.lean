import Holant.MachineRouteNativeJointModel
import Holant.MachineRouteSlotRetype

/-! The trace comparison for a cut slot is invariant under a change of
its letter names. Once the slot lifts agree at consecutive endpoints, their
interior products cancel without any agreement between spectator spaces. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Transfer ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {D A B K : Type} [Fintype D] [Fintype A] [Fintype B] [Field K]
  {P : Matrix (D × D) (D × D) K} (s : SlotLift P A)

/-- A reciprocal return at the cut is tested by the trace of its first
native matrix. -/
def TraceLaw : Prop :=
  ∀ M N : Matrix A A K,M * N = 1 → N * M = 1 →
    (partialTrace (regroupMap (C (s.bridge s M N) (s.bridge s N M))) ≠ 0 ↔ M.trace ≠ 0)

theorem TraceLaw.retype {s : SlotLift P A} (law : s.TraceLaw) (e : B ≃ A) :
    (s.retype e).TraceLaw := by
  intro M N mn nm
  let U := M.submatrix e.symm e.symm
  let V := N.submatrix e.symm e.symm
  have uv : U * V = 1 := by
    unfold U V
    rw [Matrix.submatrix_mul_equiv,mn,Matrix.submatrix_one_equiv]
  have vu : V * U = 1 := by
    unfold U V
    rw [Matrix.submatrix_mul_equiv,nm,Matrix.submatrix_one_equiv]
  have eq := law U V uv vu
  have move (X : Matrix B B K) : (X.submatrix e.symm e.symm).submatrix e e = X := by
    ext i j
    simp
  have tr : U.trace = M.trace := Equiv.sum_comp e.symm (fun i => M i i)
  rw [← s.retype_bridge e s e U V,← s.retype_bridge e s e V U,tr] at eq
  simpa only [U,V,move] using eq

theorem trace_of_cycle {n : ℕ} (Q : Fin (n+1) → Matrix (D × D) (D × D) K)
    (chart : ∀ k,SlotLift (Q k) A) (law : (chart 0).TraceLaw)
    (M N : Fin (n+1) → Matrix A A K) (mn : ∀ k,M k * N k = 1) (nm : ∀ k,N k * M k = 1) :
    let T := Y (Q 0) * (List.ofFn fun k =>
      C ((chart k).bridge (chart (finRotate _ k)) (M k) (N k))
        ((chart (finRotate _ k)).bridge (chart k) (N k) (M k))).prod
    partialTrace (regroupMap T) ≠ 0 ↔ (List.ofFn M).prod.trace ≠ 0 := by
  have inv := prod_reciprocal (List.ofFn fun i => (M i,N i)) (by
    intro z hz
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
    exact ⟨mn i,nm i⟩)
  simp only [List.map_ofFn] at inv
  have closure := closed_pure_boxes_anchored Q chart M N
  dsimp only at closure ⊢
  have dec : (fun a b : D × D => Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (D × D)) := Subsingleton.elim _ _
  rw [dec] at closure
  rw [closure]
  exact law _ _ inv.1 inv.2

end Holant.Oracle.Transfer.SlotLift

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Transfer
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {A : I → Type} [∀ i,Fintype (A i)]
  {P : Matrix D D K} {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (Word A) K} {V : Matrix (Word A) D K}

theorem Fits.routeSlot_traceLaw (h : Fits P Q canonicalSlot U V) (i : I)
    (unit : (Fintype.card (Rest A i) : K) ≠ 0) (dim : (Fintype.card (A i) : K) ≠ 0) :
    (h.routeSlot i unit).TraceLaw := by
  intro M N mn nm
  obtain ⟨f,pure,trace⟩ := h.native_closed_slot i unit dim M N mn nm
  refine f.test.trans ?_
  rw [trace]
  exact ⟨fun test => test pure,fun live _ => live⟩

end Holant.Oracle.Chart.JointFrame
