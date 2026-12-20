import Holant.MachineFibreSlotTrace
import Holant.MachineRouteOrientedSlotGauge

/-! A slot's closed trace test survives both incidence orientations and
a reciprocal change of its letter basis. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Oracle.Transfer.SlotLift
open Matrix Oracle.Chart.Transfer Oracle.Chart.JointFrame
  ClassicalSum.Cycle ClassicalSum.Cycle.Transition
open scoped Classical

variable {D A K : Type} [Fintype D] [Fintype A] [Field K]
  {P Q : Matrix (D × D) (D × D) K} {s : SlotLift P A} {t : SlotLift Q A}

theorem TraceLaw.of_matrices (law : s.TraceLaw) (u : t.U = s.U) (v : t.V = s.V) : t.TraceLaw := by
  intro M N mn nm
  unfold bridge
  rw [u,v]
  exact law M N mn nm

theorem TraceLaw.transpose (law : s.TraceLaw) : s.transpose.TraceLaw := by
  intro M N mn nm
  have inv : Mᵀ * Nᵀ = 1 := by rw [← Matrix.transpose_mul,nm,Matrix.transpose_one]
  have rev : Nᵀ * Mᵀ = 1 := by rw [← Matrix.transpose_mul,mn,Matrix.transpose_one]
  have trans (U V : Matrix A A K) :
      s.transpose.bridge s.transpose U V = (s.bridge s Uᵀ Vᵀ)ᵀ := by
    have eq : (between Uᵀ Vᵀ)ᵀ = between U V := rfl
    simp only [bridge,SlotLift.transpose,Matrix.transpose_mul,eq,Matrix.mul_assoc]
  have h := law Mᵀ Nᵀ inv rev
  rw [Matrix.trace_transpose] at h
  rw [trans,trans]
  let T := C (s.bridge s Mᵀ Nᵀ) (s.bridge s Nᵀ Mᵀ)
  change (partialTrace (regroupMap T))ᵀ ≠ 0 ↔ _
  refine Iff.trans (not_congr ?_) h
  exact ⟨fun eq => Matrix.ext fun i j => congrFun (congrFun eq j) i,
    fun eq => by rw [eq,Matrix.transpose_zero]⟩

theorem TraceLaw.oriented (law : s.TraceLaw) (side : Bool) : (s.oriented side).TraceLaw := by
  cases side
  · exact law
  · exact law.transpose

theorem TraceLaw.gaugePullback (law : s.TraceLaw) (L R : Matrix A A K)
    (lr : L * R = 1) (rl : R * L = 1) : (s.gaugePullback L R lr rl).TraceLaw := by
  intro M N mn nm
  have inverse (U V : Matrix A A K) (h : U * V = 1) :
      L * U * R * (L * V * R) = 1 := by
    rw [show L * U * R * (L * V * R) = L * (U * (R * L) * V) * R by
      simp only [Matrix.mul_assoc],rl,Matrix.mul_one,h,Matrix.mul_one,lr]
  have changeBasis (U V : Matrix A A K) :
      (s.gaugePullback L R lr rl).bridge (s.gaugePullback L R lr rl) U V =
        s.bridge s (L * U * R) (L * V * R) := by
    change s.U * between L R * between U V * (between R L * s.V) = _
    rw [Matrix.mul_assoc s.U,between_mul,← Matrix.mul_assoc,
      Matrix.mul_assoc s.U,between_mul]
    simp only [bridge,Matrix.mul_assoc]
  rw [changeBasis,changeBasis,law _ _ (inverse M N mn) (inverse N M nm),
    Matrix.trace_mul_comm (L * M) R,← Matrix.mul_assoc,rl,Matrix.one_mul]

end Holant.Oracle.Transfer.SlotLift

namespace Holant.Oracle.Chart.JointFrame
open Matrix Oracle.Transfer
open scoped Classical

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [Field K]
  {d : ℕ} {s : Shape I d} {P : Matrix D D K}
  {Q : I → Matrix (D × D) (D × D) K}
  {U : Matrix D (ShapeWord s) K} {V : Matrix (ShapeWord s) D K}

theorem Fits.routeShapeSlot_traceLaw (h : Fits P Q (shapeSlot s) U V) (i : I)
    (positive : 0 < (s i).val) (unit : (Fintype.card (Rest (ShapeLetter s) i) : K) ≠ 0)
    (dim : (Fintype.card (ShapeLetter s i) : K) ≠ 0) :
    (h.routeShapeSlot i positive unit).TraceLaw := by
  exact (h.routing.routeSlot_traceLaw i unit dim).of_matrices rfl rfl

end Holant.Oracle.Chart.JointFrame
