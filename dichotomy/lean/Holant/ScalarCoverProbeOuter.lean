import Holant.ScalarCoverPanelOuter

/-! Splitting a rank-one outer product over the valuation ring. A
diagonal entry survives reduction because the trace is one. Its
reciprocal fixes the two factors in mutually inverse scales. -/
set_option autoImplicit false
set_option maxHeartbeats 280000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix Descent
open scoped Classical

variable {L D : Type} [Field L] [Fintype D] {ν : Place L}

omit [Fintype D] in
theorem probeOuter_map {R T : Type} [CommRing R] [CommRing T] (φ : R →+* T)
    (w : R) (U V : Matrix D D R) :
    (w • pairedOuter U Vᵀ).map φ =
      φ w • pairedOuter (U.map φ) (V.map φ)ᵀ := by
  ext
  simp [pairedOuter,Matrix.vecMulVec_apply,flat]

theorem probeOuter_split (O : Matrix (D × D) (D × D) ν.A)
    (A B : Matrix D D ℂ) (w : ν.Aˣ)
    (eq : O.map ν.A.subtype = ν.A.subtype w.val • pairedOuter A Bᵀ)
    (norm : trace O = 1) :
    ∃ U V : Matrix D D ν.A, ∃ c : ℂˣ,
      U.map ν.A.subtype = c.val • A ∧ V.map ν.A.subtype = c.inv • B ∧
      O = w.val • pairedOuter U Vᵀ := by
  have existsPivot : ∃ z,ν.reduce (O z z) ≠ 0 := by
    by_contra! h
    have one := congrArg ν.reduce norm
    simp [Matrix.trace,Matrix.diag_apply,h] at one
  obtain ⟨z,hz⟩ := existsPivot
  have unit : IsUnit (O z z) := by
    rw [ν.A.valuation_eq_one_iff]
    exact (ν.unit_iff _).mp hz
  let d := unit.unit
  let U : Matrix D D ν.A := Matrix.of fun i j => O (i,j) z
  let V : Matrix D D ν.A := Matrix.of fun i j => d.inv * w.inv * O z (j,i)
  have formula (u v : D × D) :
      ν.A.subtype (O u v) = ν.A.subtype w.val * (A u.1 u.2 * B v.2 v.1) :=
    congrArg (fun T : Matrix (D × D) (D × D) ℂ => T u v) eq
  let r := ν.A.subtype w.val * B z.2 z.1
  have dr : (ν.A.subtype d.inv * A z.1 z.2) * r = 1 := by
    unfold r
    rw [show ν.A.subtype d.inv * A z.1 z.2 * (ν.A.subtype w.val * B z.2 z.1) =
        ν.A.subtype d.inv * (ν.A.subtype w.val * (A z.1 z.2 * B z.2 z.1)) by ac_rfl,
      ← formula,← map_mul,show d.inv * O z z = 1 from d.inv_val,map_one]
  let c : ℂˣ := ⟨r,ν.A.subtype d.inv * A z.1 z.2,(mul_comm _ _).trans dr,dr⟩
  have hu : U.map ν.A.subtype = c.val • A := by
    ext i j
    change ν.A.subtype (O (i,j) z) = r * A i j
    rw [formula]
    unfold r
    ac_rfl
  have hv : V.map ν.A.subtype = c.inv • B := by
    ext i j
    change ν.A.subtype (d.inv * w.inv * O z (j,i)) = (ν.A.subtype d.inv * A z.1 z.2) * B i j
    rw [map_mul,map_mul,formula]
    have cancel : ν.A.subtype w.inv * ν.A.subtype w.val = 1 := by
      rw [← map_mul,w.inv_val,map_one]
    rw [mul_assoc,← mul_assoc (ν.A.subtype w.inv),cancel,one_mul,mul_assoc]
  refine ⟨U,V,c,hu,hv,?_⟩
  have same : O.map ν.A.subtype = (w.val • pairedOuter U Vᵀ).map ν.A.subtype := by
    rw [eq,probeOuter_map,hu,hv]
    ext i j
    change ν.A.subtype w.val * (A i.1 i.2 * B j.2 j.1) = ν.A.subtype w.val * (c.val * A i.1 i.2 * (c.inv * B j.2 j.1))
    rw [show c.val * A i.1 i.2 * (c.inv * B j.2 j.1) =
        c.val * c.inv * (A i.1 i.2 * B j.2 j.1) by ac_rfl,c.val_inv,one_mul]
  exact Matrix.ext fun i j => ν.A.subtype_injective
    (congrArg (fun T : Matrix (D × D) (D × D) ℂ => T i j) same)

end Holant.Oracle.Chart.Weyl
