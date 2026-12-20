import Holant.MachineFibreLineReverse
import Holant.ClassicalRouteChartFrame
import Holant.ClassicalRoutePeerUnit

/-! The line predicate in a spin frame, and its covariance under a
transition box and reversal of a physical incidence. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Oracle.Transfer
open Matrix ClassicalSum.Cycle ClassicalSum.Cycle.Transition Chart Chart.Transfer Pauli.Route
open scoped Classical

variable {D K L : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]
  {ν : Descent.Place L} {φ : K →+* L} {Q : Relay.Label D ℂ} {R : Relay.Label D K}

def LineFrame (ν : Descent.Place L) (φ : K →+* L) (s : SpinFrame D L)
    (Q : Relay.Label D ℂ) (R : Relay.Label D K) : Prop :=
  Along ν (s.1.reframe s.1 Q) (s.2.reframe s.2 (R.map φ))

theorem lineFrame_iff (a : ChartFrame D D L) :
    LineFrame ν φ a.routeSpin Q R ↔ a.HoldsMatrixSector ν φ Q R := by
  change Along ν (a.complexSpin.reframe a.complexSpin Q)
    (a.fieldSpin.inverse * R.map φ * a.fieldSpin.direct) ↔ _
  rw [a.complexSpin_reframe]
  constructor
  · intro h
    refine ⟨_,h,?_⟩
    rw [← a.fieldSpin_reframe]
    change _ = a.fieldSpin.direct * (_ * _ * _) * a.fieldSpin.inverse
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a.fieldSpin.direct_inverse,
      Matrix.one_mul,Matrix.mul_assoc,a.fieldSpin.direct_inverse,Matrix.mul_one]
  · rintro ⟨T,h,eq⟩
    rw [eq,← a.fieldSpin_reframe,a.fieldSpin.cancel]
    exact h

theorem LineFrame.move {a b : SpinFrame D L} {n : ℕ} (e : Fin n ≃ D × D)
    (B : Box n K) (T : MapOn (D × D) ℂ)
    (read : (Comparison.ofSpinFrames e ν.A.subtype ν.reduce φ Subtype.val_injective).reads a b
      (T.submatrix (e.prodCongr e) (e.prodCongr e)) B)
    (h : LineFrame ν φ a Q R) :
    LineFrame ν φ b (linePush T Q) (linePush (unnumberTransfer e B) R) := by
  have ht := Comparison.along_ofSpinFrames read
  rw [unnumberTransfer,submatrix_inverse] at ht
  have p := linePush_along ht h
  change Along ν
    (linePush _ (a.1.matrixLift.U * Q * a.1.matrixLift.V))
    (linePush _ (a.2.matrixLift.U * R.map φ * a.2.matrixLift.V)) at p
  rw [linePush_reframe,linePush_reframe] at p
  unfold LineFrame
  rw [linePush_map]
  exact p

theorem dual_reframe (a : Coordinates D K) (P : Relay.Label D K) :
    a.dual.reframe a.dual (lineSide true P) = lineSide true (a.reframe a P) := by
  let e := Equiv.prodComm D D
  change C a.Vᵀ a.Uᵀ * P.submatrix e e * C a.Uᵀ a.Vᵀ =
    (C a.U a.V * P * C a.V a.U).submatrix e e
  rw [← Matrix.submatrix_mul_equiv _ _ e e e,← Matrix.submatrix_mul_equiv _ _ e e e]
  rw [show (C a.U a.V).submatrix e e = C a.Vᵀ a.Uᵀ from stack_peer_swap _ _,
    show (C a.V a.U).submatrix e e = C a.Uᵀ a.Vᵀ from stack_peer_swap _ _]

theorem LineFrame.dual {a : SpinFrame D L} (h : LineFrame ν φ a Q R) :
    LineFrame ν φ a.dual (lineSide true Q) (lineSide true R) := by
  change Along ν (a.1.dual.reframe a.1.dual (lineSide true Q))
    (a.2.dual.reframe a.2.dual (lineSide true (R.map φ)))
  rw [dual_reframe,dual_reframe]
  obtain ⟨T,r,s⟩ := h
  exact ⟨T.submatrix Prod.swap Prod.swap,congrArg (lineSide true) r,congrArg (lineSide true) s⟩

end Holant.Oracle.Transfer
