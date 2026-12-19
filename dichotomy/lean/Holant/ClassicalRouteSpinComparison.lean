import Holant.ClassicalRouteFieldComparison
import Holant.ClassicalRouteNativeReduction
import Holant.ClassicalRoutePoweredNumbered
import Holant.MachineScanPlace

/-! Use the original spin pairing in the comparison of numbered route
keys. Multiplication and trace pairing use the existing comparison.
The closed comparison also supplies the integral regrouped moment. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section

namespace Holant.Pauli.Route

open Matrix ClassicalSum.Family ClassicalSum.Cycle Oracle.Chart.Transfer
open scoped Classical

variable {X Y K : Type} [Field K] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

def Coordinates.reindex (a : Coordinates X K) (e : Y ≃ X) : Coordinates Y K where
  U := a.U.submatrix e e
  V := a.V.submatrix e e
  uv := by rw [Matrix.submatrix_mul_equiv _ _ e e e,a.uv,Matrix.submatrix_one_equiv]
  vu := by rw [Matrix.submatrix_mul_equiv _ _ e e e,a.vu,Matrix.submatrix_one_equiv]

theorem Coordinates.reframe_reindex (a b : Coordinates X K) (e : Y ≃ X) (T : MapOn X K) :
    (a.reframe b T).submatrix (e.prodCongr e) (e.prodCongr e) =
      (a.reindex e).reframe (b.reindex e) (T.submatrix (e.prodCongr e) (e.prodCongr e)) := by
  unfold Coordinates.reframe
  rw [← Matrix.submatrix_mul_equiv _ _ (e.prodCongr e) (e.prodCongr e) (e.prodCongr e),
    ← Matrix.submatrix_mul_equiv _ _ (e.prodCongr e) (e.prodCongr e) (e.prodCongr e)]
  rfl

omit [Field K] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
theorem submatrix_inverse (e : Y ≃ X) (T : MapOn X K) :
    (T.submatrix (e.prodCongr e) (e.prodCongr e)).submatrix
      (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm) = T := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [Matrix.submatrix_apply,Equiv.prodCongr_apply,Prod.map_apply,Equiv.apply_symm_apply]

theorem Coordinates.reframe_unindex (a b : Coordinates X K) (e : Y ≃ X) (T : MapOn Y K) :
    ((a.reindex e).reframe (b.reindex e) T).submatrix
      (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm) =
        a.reframe b (T.submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm)) := by
  let U := T.submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm)
  have h := a.reframe_reindex b e U
  have undo : U.submatrix (e.prodCongr e) (e.prodCongr e) = T := submatrix_inverse e.symm T
  rw [undo] at h
  exact (congrArg (fun M : MapOn Y K => M.submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm))
    h.symm).trans (submatrix_inverse e (a.reframe b U))

variable {Ω O L : Type} [Fintype Ω] [DecidableEq Ω] [CommRing O] [Field L] {d : ℕ}

def numberedGauge (e : Fin d ≃ Ω × Ω) (a : Coordinates Ω K) : Coordinates (Fin d) K :=
  a.matrixLift.reindex e

omit [Field K] [Fintype Ω] [DecidableEq Ω] [CommRing O] [Field L] in
def unnumberTransfer (e : Fin d ≃ Ω × Ω) (T : MapOn (Fin d) K) : MapOn (Ω × Ω) K :=
  T.submatrix (e.symm.prodCongr e.symm) (e.symm.prodCongr e.symm)

omit [Field K] [Fintype Ω] [DecidableEq Ω] [CommRing O] [Field L] in
theorem number_unnumber (e : Fin d ≃ Ω × Ω) (T : MapOn (Fin d) K) :
    (unnumberTransfer e T).submatrix (e.prodCongr e) (e.prodCongr e) = T :=
  submatrix_inverse e.symm T

omit [CommRing O] [Field L] in
theorem gate_numbered_regroup (e : Fin d ≃ Ω × Ω) (T : MapOn (Fin d) K) (m : ℕ) :
    gate m (T.submatrix (numberedRegroup e) (numberedRegroup e)) =
      gate m (regroupMap (unnumberTransfer e T)) := by
  have h := numbered_regroup_submatrix e (unnumberTransfer e T)
  rw [number_unnumber] at h
  rw [h,gate_reindex]

omit [DecidableEq Ω] [CommRing O] [Field L] in
theorem partialTrace_numbered_regroup (e : Fin d ≃ Ω × Ω) (T : MapOn (Fin d) K) :
    partialTrace (T.submatrix (numberedRegroup e) (numberedRegroup e)) ≠ 0 ↔
      partialTrace (regroupMap (unnumberTransfer e T)) ≠ 0 := by
  have h := numbered_regroup_test e (unnumberTransfer e T)
  rwa [number_unnumber] at h

abbrev SpinFrame (Ω L : Type) [Fintype Ω] [DecidableEq Ω] [Field L] :=
  Coordinates Ω ℂ × Coordinates Ω L

def Comparison.ofSpinFrames (e : Fin d ≃ Ω × Ω) (φ : O →+* ℂ) (ρ : O →+* L) (j : K →+* L)
    (hφ : Function.Injective φ) :
    Comparison (φ.comp (residueDomain ρ j).subtype) (residueRestrict ρ j) d where
  Pos := SpinFrame Ω L
  reads a b := InFrames φ ρ j (numberedGauge e a.1,numberedGauge e a.2)
    (numberedGauge e b.1,numberedGauge e b.2)
  functional h g := (Comparison.ofFieldFrames φ ρ j hφ).functional h g
  multiply h g := (Comparison.ofFieldFrames φ ρ j hφ).multiply h g
  zero h g := (Comparison.ofFieldFrames φ ρ j hφ).zero h g
  moment h m := (Comparison.ofFieldFrames φ ρ j hφ).moment h m

variable {e : Fin d ≃ Ω × Ω} {φ : O →+* ℂ} {ρ : O →+* L} {j : K →+* L} {hφ : Function.Injective φ}

theorem Comparison.regrouped_moment_ofSpinFrames {a : SpinFrame Ω L}
    {M : Map (Fin d) (Fin d)} {T : Oracle.Transfer.Box d K}
    (h : (Comparison.ofSpinFrames e φ ρ j hφ).reads a a M T) (m : ℕ) :
    ∃ z : residueDomain ρ j,
      (φ.comp (residueDomain ρ j).subtype) z = gate m (regroupMap (unnumberTransfer e M)) ∧
      residueRestrict ρ j z = gate m (regroupMap (unnumberTransfer e T)) := by
  obtain ⟨P,hP,hR⟩ := h
  have left : (unnumberTransfer e P).map φ = a.1.matrixLift.reframe a.1.matrixLift (unnumberTransfer e M) := by
    change unnumberTransfer e (P.map φ) = _
    rw [hP]
    exact a.1.matrixLift.reframe_unindex a.1.matrixLift e M
  have right : (unnumberTransfer e P).map ρ =
      a.2.matrixLift.reframe a.2.matrixLift ((unnumberTransfer e T).map j) := by
    change unnumberTransfer e (P.map ρ) = _
    rw [hR]
    exact a.2.matrixLift.reframe_unindex a.2.matrixLift e (T.map j)
  exact native_moment_restrict ⟨unnumberTransfer e P,left,right⟩ m

theorem Comparison.along_ofSpinFrames {v : Descent.Place L} {a b : SpinFrame Ω L}
    {M : Map (Fin d) (Fin d)} {T : Oracle.Transfer.Box d K}
    (h : (Comparison.ofSpinFrames e v.A.subtype v.reduce j Subtype.val_injective).reads a b M T) :
    Along v (a.1.matrixLift.reframe b.1.matrixLift (unnumberTransfer e M))
      (a.2.matrixLift.reframe b.2.matrixLift ((unnumberTransfer e T).map j)) := by
  obtain ⟨P,hP,hR⟩ := h
  refine ⟨unnumberTransfer e P,?_,?_⟩
  · change unnumberTransfer e (P.map v.A.subtype) = _
    rw [hP]
    exact a.1.matrixLift.reframe_unindex b.1.matrixLift e M
  · change unnumberTransfer e (P.map v.reduce) = _
    rw [hR]
    exact a.2.matrixLift.reframe_unindex b.2.matrixLift e (T.map j)

end Holant.Pauli.Route
