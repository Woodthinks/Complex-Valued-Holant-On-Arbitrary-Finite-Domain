import Holant.MachineTerminalFramedGrid
import Holant.ClassicalRouteSpinComparison
import Holant.ClassicalRouteTransferLift
import Holant.MachineRouteSpinFrames

/-! Convert the paired terminal replay chart to the reciprocal spin
coordinates used by route comparisons. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Oracle.Chart.Transfer

open Matrix Channel Channel.Filtration Channel.Filtration.ReplayOp Descent
  ClassicalSum.Cycle ClassicalSum.Cycle.Transition Pauli.Route
open scoped Classical Kronecker

variable {D K L : Type} [Fintype D] [DecidableEq D] [Field K] [Field L]

def ChartFrame.complexSpin (a : ChartFrame D D L) : Coordinates D ℂ :=
  ⟨a.source.g.val,a.source.g.inv,a.source.g.val_inv,a.source.g.inv_val⟩

def ChartFrame.fieldSpin (a : ChartFrame D D L) : Coordinates D L :=
  ⟨a.numeric.u,a.numeric.v,a.numeric.uv,a.numeric.vu⟩

def ChartFrame.routeSpin (a : ChartFrame D D L) : SpinFrame D L :=
  (a.complexSpin,a.fieldSpin.inverseFrame)

namespace ChartFrame

variable (a : ChartFrame D D L)

theorem complexSpin_reframe (Q : Channel.Op (D × D)) :
    a.complexSpin.reframe a.complexSpin Q = Controlled.conj (a.source.pair a.source.dual).g Q := by
  change C a.source.g.val a.source.g.inv * Q * C a.source.g.inv a.source.g.val =
    (a.source.g.val ⊗ₖ a.source.g.invᵀ) * Q * (a.source.g.inv ⊗ₖ a.source.g.valᵀ)
  rw [conjugation_eq_pair,conjugation_eq_pair]

theorem fieldSpin_reframe (Q : Matrix (D × D) (D × D) L) :
    a.fieldSpin.reframe a.fieldSpin Q = (a.numeric.pair a.numeric.dual).push Q := by
  change C a.numeric.u a.numeric.v * Q * C a.numeric.v a.numeric.u =
    (a.numeric.u ⊗ₖ a.numeric.vᵀ) * Q * (a.numeric.v ⊗ₖ a.numeric.uᵀ)
  rw [conjugation_eq_pair,conjugation_eq_pair]

variable {a} {ν : Place L} {j : K →+* L}
  {Q Q' : Channel.Op (D × D)} {R R' : Matrix (D × D) (D × D) K}

theorem HoldsMatrixSector.mul (h : a.HoldsMatrixSector ν j Q R)
    (g : a.HoldsMatrixSector ν j Q' R') : a.HoldsMatrixSector ν j (Q * Q') (R * R') := by
  unfold HoldsMatrixSector at *
  rw [Controlled.conj_mul]
  exact h.mul g

theorem HoldsMatrixSector.unique (h : a.HoldsMatrixSector ν j Q R)
    (g : a.HoldsMatrixSector ν j Q R') : R = R' :=
  BasisMap.Holds.unique h g

/-- The same terminal slot supplies the matrix-level comparison needed
by a reset visit, before the two slots are boxed into a transfer. -/
theorem HoldsMatrixSector.to_numbered_along (h : a.HoldsMatrixSector ν j Q R)
    {d : ℕ} (e : Fin d ≃ D × D) :
    let c := numberedGauge e a.routeSpin.1
    let f := numberedGauge e a.routeSpin.2
    Along ν (c.U * Q.submatrix e e * c.V)
      (f.U * (R.submatrix e e).map j * f.V) := by
  obtain ⟨T,hT,eq⟩ := h
  rw [← a.complexSpin_reframe] at hT
  rw [← a.fieldSpin_reframe] at eq
  let c := numberedGauge e a.complexSpin
  let f := numberedGauge e a.fieldSpin
  have along : Along ν (c.U * Q.submatrix e e * c.V) (T.submatrix e e) := by
    obtain ⟨B,hB,hR⟩ := hT
    refine ⟨B.submatrix e e,?_,?_⟩
    · change (B.map ν.A.subtype).submatrix e e = _
      rw [hB]
      change (a.complexSpin.direct * Q * a.complexSpin.inverse).submatrix e e = _
      change _ = (a.complexSpin.direct.submatrix e e * Q.submatrix e e) *
        a.complexSpin.inverse.submatrix e e
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    · exact congrArg (fun B : Matrix (D × D) (D × D) L => B.submatrix e e) hR
  have numeric : (R.submatrix e e).map j = f.U * T.submatrix e e * f.V := by
    change (R.map j).submatrix e e = _
    rw [eq]
    change (a.fieldSpin.direct * T * a.fieldSpin.inverse).submatrix e e = _
    change _ = (a.fieldSpin.direct.submatrix e e * T.submatrix e e) *
      a.fieldSpin.inverse.submatrix e e
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  have undo : f.V * (R.submatrix e e).map j * f.U = T.submatrix e e := by
    rw [numeric]
    calc
      f.V * (f.U * T.submatrix e e * f.V) * f.U =
          (f.V * f.U) * T.submatrix e e * (f.V * f.U) := by simp only [Matrix.mul_assoc]
      _ = T.submatrix e e := by rw [f.vu,Matrix.one_mul,Matrix.mul_one]
  change Along ν (c.U * Q.submatrix e e * c.V)
    (f.V * (R.submatrix e e).map j * f.U)
  rw [undo]
  exact along

theorem HoldsMatrixSector.toRoute (h : a.HoldsMatrixSector ν j Q R)
    {d : ℕ} (e : Fin d ≃ D × D) :
    (Comparison.ofSpinFrames e ν.A.subtype ν.reduce j Subtype.val_injective).reads
      a.routeSpin a.routeSpin (Y (Q.submatrix e e)) (Y (R.submatrix e e)) := by
  obtain ⟨T,hT,eq⟩ := h
  rw [← a.complexSpin_reframe] at hT
  rw [← a.fieldSpin_reframe] at eq
  let c := numberedGauge e a.complexSpin
  let f := numberedGauge e a.fieldSpin
  have along : Along ν (c.U * (Q.submatrix e e) * c.V) (T.submatrix e e) := by
    obtain ⟨B,hB,hR⟩ := hT
    refine ⟨B.submatrix e e,?_,?_⟩
    · change (B.map ν.A.subtype).submatrix e e = _
      rw [hB]
      change (a.complexSpin.direct * Q * a.complexSpin.inverse).submatrix e e = _
      change _ = (a.complexSpin.direct.submatrix e e * Q.submatrix e e) *
        a.complexSpin.inverse.submatrix e e
      rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
    · exact congrArg (fun B : Matrix (D × D) (D × D) L => B.submatrix e e) hR
  have numeric : (R.submatrix e e).map j = f.U * (T.submatrix e e) * f.V := by
    change (R.map j).submatrix e e = _
    rw [eq]
    change (a.fieldSpin.direct * T * a.fieldSpin.inverse).submatrix e e = _
    change _ = (a.fieldSpin.direct.submatrix e e * T.submatrix e e) *
      a.fieldSpin.inverse.submatrix e e
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv]
  have product : Along ν (Y (c.U * Q.submatrix e e * c.V)) (Y (T.submatrix e e)) :=
    along.transfer_conjugation along
  have source : c.reframe c (Y (Q.submatrix e e)) =
      Y (c.U * Q.submatrix e e * c.V) := by
    rw [Coordinates.reframe_conjugation]
    simp only [Matrix.mul_assoc]
  rw [← source] at product
  apply InFrames.of_reduction (T := Y (T.submatrix e e)) (s := f) (t := f) product
  rw [Coordinates.reframe_conjugation,← Matrix.mul_assoc,← numeric]
  ext u v
  simp only [Y,C,ClassicalSum.Cycle.conjugation,Matrix.of_apply,Matrix.map_apply,map_mul]

theorem holds_spin_conjugation {E : Channel.Op D} {P : Matrix D D K}
    (h : a.numeric.Holds ν j (Controlled.conj a.source.g E) P) :
    a.HoldsMatrixSector ν j (Y E) (Y P) := by
  obtain ⟨V,hV,eq⟩ := h
  refine ⟨Y V,?_,?_⟩
  · rw [← a.complexSpin_reframe,a.complexSpin.reframe_conjugation]
    simp only [complexSpin,Controlled.conj,Matrix.mul_assoc] at hV ⊢
    exact hV.transfer_conjugation hV
  · change (C P P).map j = _
    ext i k
    have m : (C P P).map j = C (P.map j) (P.map j) := by
      ext u v
      exact map_mul j _ _
    rw [m,eq]
    exact congrFun (congrFun (adjoint_spin_frame a.numeric.u a.numeric.v a.numeric.u a.numeric.v V V).symm i) k

theorem HoldsMatrixSector.supported {E : Channel.Op D} {P : Matrix D D K}
    (h : a.HoldsMatrixSector ν j Q R)
    (s : a.numeric.Holds ν j (Controlled.conj a.source.g E) P)
    (left : Y E * Q = Q) (right : Q * Y E = Q) : Y P * R = R ∧ R * Y P = R := by
  have p := holds_spin_conjugation s
  exact ⟨(left ▸ p.mul h).unique h,(right ▸ h.mul p).unique h⟩

end ChartFrame
end Holant.Oracle.Chart.Transfer
