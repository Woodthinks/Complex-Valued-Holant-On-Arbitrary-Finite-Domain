import Holant.ResidueEmpiricalChart

/-! The valuation correction of a fitted tensor already factors through
the individual real and angular toral directions. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli.Sites.Toral
open Cook.Directed Channel Channel.Filtration.Local Descent

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [Nonempty D] [Fintype W] [∀ w,Fintype (I w)] [∀ w,DecidableEq (I w)]
  {G : Bundle C} {S : Set (Gate G D)} {N : Sites S I (fun _ => D)}
  (r : N.Toral) (v : Place k) {p : ℕ} [CharP k p] (hp : p.Prime)
  {w : W} (m t : Directions (r.localDirections w))

theorem orderMagnitude_at (i : I w) (j : D) :
    (Real.exp ((1/2 : ℝ) * ((r.orderMagnitude v hp m t) i).val j) : ℂ) =
      power p (v.totalOrd hp (angleUnit ((t i).val j) * (Real.exp ((1/2 : ℝ) * (m i).val j) : ℂ))) := by
  have he : (v.totalOrd hp (angleUnit ((t i).val j) * (Real.exp ((1/2 : ℝ) * (m i).val j) : ℂ)) : ℝ) =
      v.realLinear hp Complex.I ((t i).val j) + v.realLinear hp (1/2) ((m i).val j) := by
    have ha : angleUnit ((t i).val j) ≠ 0 := Complex.exp_ne_zero _
    have hm : (Real.exp ((1/2 : ℝ) * (m i).val j) : ℂ) ≠ 0 := by simp
    rw [v.totalOrd_mul hp ha hm,Rat.cast_add,v.totalOrd_height hp]
    simp only [angleUnit,v.totalOrd_exp hp,Descent.Place.realLinear_apply]
  have ex : (1/2 : ℝ) * ((r.orderMagnitude v hp m t) i).val j =
      (v.totalOrd hp (angleUnit ((t i).val j) * (Real.exp ((1/2 : ℝ) * (m i).val j) : ℂ)) : ℝ) *
        Real.log p := by
    rw [he]
    change (1/2 : ℝ) * ((2 * Real.log p) *
      (v.realLinear hp Complex.I ((t i).val j) + v.realLinear hp (1/2) ((m i).val j))) = _
    ring
  rw [ex,power,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_ratCast,
    Complex.ofReal_log (Nat.cast_nonneg p),Complex.ofReal_natCast]

theorem normalized_incidence_unit (rational : v.Rational p) (i : I w) (j : D) :
    Channel.Filtration.ReplayOp.Good v
      ((Real.exp ((1/2 : ℝ) * ((r.orderMagnitude v hp m t) i).val j) : ℂ) /
        (angleUnit ((t i).val j) * (Real.exp ((1/2 : ℝ) * (m i).val j) : ℂ))) := by
  let a := angleUnit ((t i).val j) * (Real.exp ((1/2 : ℝ) * (m i).val j) : ℂ)
  have live : a ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (by simp)
  obtain ⟨q,hq⟩ := rational a live
  have h : v.Has p (power p q / a) (q - q) :=
    (show v.Has p (power p q) q from rfl).div hq
  rw [r.orderMagnitude_at v hp m t i j,v.totalOrd_has hp live hq]
  change v.A.valuation (power p q / a) = 1
  simpa [Place.Has,power] using h

end Holant.Pauli.Sites.Toral

namespace Holant.Many.Restart.EmpiricalScan.NormalModel
open Matrix Pauli Cook.Directed Channel.Filtration Descent
open Channel.Filtration.Physical (Input kind)
open Channel.Filtration.ReplayOp
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u,Fintype (I u)] [∀ u,DecidableEq (I u)]
  {pin : (Σ u,I u) ≃ C × Bool} {b : ℕ} {M : FiniteForm.Menu} {L : Finset ℂ}
  {extra : Set ℂ} {y : Input k D I} (n : NormalModel pin b M L extra y)

def scanIncidenceFactor (w : W) (i : I w) (j : D) : ℂ := by
  let _ : CharP k n.p := n.characteristic
  exact ((Real.exp ((1/2 : ℝ) * (n.fitted.normalizedDirections n.prime w i).val j) : ℂ) *
    n.fitted.incidenceFactor w i j) / Sites.Toral.quarter (spectra D b) ((n.scan.z w i).val j)

theorem scanIncidenceFactor_good (w : W) (i : I w) (j : D) :
    Good n.place (n.scanIncidenceFactor w i j) := by
  let _ : CharP k n.p := n.characteristic
  have h := n.fitted.r.normalized_incidence_unit n.place n.prime (n.fitted.w w) (n.fitted.t w)
    n.rational i j
  have q := Sites.Toral.quarter_good n.place
    (fun a ha => n.conditions.spectral a (.inl (.inl ha))) ((n.scan.z w i).val j)
  simpa only [scanIncidenceFactor,Fitted.incidenceFactor,Fitted.normalizedDirections,div_eq_mul_inv]
    using h.mul q.inv

def scanIncidenceUnit (w : W) (i : I w) (j : D) : n.place.A :=
  ⟨n.scanIncidenceFactor w i j,
    (n.place.A.valuation_le_one_iff _).mp (n.scanIncidenceFactor_good w i j).le⟩

theorem scanIncidenceUnit_live (w : W) (i : I w) (j : D) :
    n.place.reduce (n.scanIncidenceUnit w i j) ≠ 0 := by
  have h : n.place.Has n.p (n.scanIncidenceFactor w i j) 0 := by
    simpa [Place.Has,power,Good] using n.scanIncidenceFactor_good w i j
  obtain ⟨a,live,eq⟩ := h.factor
  have ha : a = n.scanIncidenceUnit w i j := Subtype.ext (by simpa [power,scanIncidenceUnit] using eq.symm)
  exact ha ▸ live

theorem scanIncidenceFactor_prod (w : W) (z : I w → D) :
    let _ : CharP k n.p := n.characteristic
    (∏ i, n.scanIncidenceFactor w i (z i)) * n.scan.r.quarterFactor n.scan.z (spectra D b) w z =
      n.scan.r.multiplier (n.fitted.normalizedDirections n.prime w) 0 z /
        n.scan.r.multiplier (n.scan.adjusted w) (n.phase w) z := by
  let _ : CharP k n.p := n.characteristic
  have hc (i : I w) : Sites.Toral.quarter (spectra D b) ((n.scan.z w i).val (z i)) ≠ 0 := by
    exact fun hz => by
      have q := Sites.Toral.quarter_good n.place
        (fun a ha => n.conditions.spectral a (.inl (.inl ha))) ((n.scan.z w i).val (z i))
      rw [hz,Good,map_zero] at q
      exact zero_ne_one q
  unfold Sites.Toral.quarterFactor
  rw [← Finset.prod_mul_distrib]
  have he (i : I w) : n.scanIncidenceFactor w i (z i) *
      Sites.Toral.quarter (spectra D b) ((n.scan.z w i).val (z i)) =
        (Real.exp ((1/2 : ℝ) * (n.fitted.normalizedDirections n.prime w i).val (z i)) : ℂ) *
          n.fitted.incidenceFactor w i (z i) := by
    exact div_mul_cancel₀ _ (hc i)
  simp only [he,Finset.prod_mul_distrib]
  have mag : (∏ i, (Real.exp ((1/2 : ℝ) * (n.fitted.normalizedDirections n.prime w i).val (z i)) : ℂ)) =
      n.scan.r.multiplier (n.fitted.normalizedDirections n.prime w) 0 z := by
    rw [← Complex.ofReal_prod,← Real.exp_sum,← Finset.mul_sum]
    simp [Sites.Toral.multiplier,Channel.angleUnit]
  have inc : (∏ i, n.fitted.incidenceFactor w i (z i)) =
      (n.scan.r.multiplier (n.scan.adjusted w) (n.phase w) z)⁻¹ := by
    simp only [Fitted.incidenceFactor]
    rw [Finset.prod_inv_distrib,Finset.prod_mul_distrib,← Complex.ofReal_prod,← Real.exp_sum,
      ← Finset.mul_sum]
    rfl
  rw [mag,inc,div_eq_mul_inv]

theorem empirical_residue_coordinates :
    ∃ a : W → k, (∀ w,a w ≠ 0) ∧
      ∀ w x, y w x = (a w * ∏ i, n.place.reduce
        (n.scanIncidenceUnit w i (n.scan.r.refined pin (Physical.edge pin w i) (x i)))) *
          reduce n.place n.empiricalPrimal w x := by
  let _ : CharP k n.p := n.characteristic
  let m := n.fitted
  obtain ⟨a,h,live,answer,value⟩ := m.entry_toral_lift n.prime n.rational n.conditions.admissible
  refine ⟨fun w => n.place.reduce (a w),live,?_⟩
  intro w x
  let z := kind pin (n.scan.r.refined pin) w x
  let D₀ := m.r.multiplier (m.w w) (m.t w) z
  let D₁ := m.r.multiplier (m.normalizedDirections n.prime w) 0 z
  let c := m.c w / m.r.c w
  have hc : c ≠ 0 := div_ne_zero (m.nonzero w) (m.r.hc w)
  have base := m.represents w x
  have normalized := m.r.paired_chart (m.normalizedDirections n.prime) 0 m.c n.restart.aligned m.preserves w x
  change _ = (c / D₀) * m.table w x at base
  change _ = (c / D₁) * m.normalizedTable n.prime w x at normalized
  have eq := normalized.symm.trans base
  have table : D₁ / D₀ * m.table w x = m.normalizedTable n.prime w x := by
    calc
      _ = (D₁ / c) * ((c / D₀) * m.table w x) := by
        rw [← mul_assoc,div_mul_div_cancel₀ hc]
      _ = (D₁ / c) * ((c / D₁) * m.normalizedTable n.prime w x) := by rw [eq]
      _ = _ := by rw [← mul_assoc,div_mul_div_cancel₀ hc,div_self (m.r.multiplier_ne _ _ _),one_mul]
  have factors : (∏ i, n.scanIncidenceFactor w i (z i)) *
      n.scan.r.quarterFactor n.scan.z (spectra D b) w z = D₁ / D₀ :=
    n.scanIncidenceFactor_prod w z
  have lifted : h w x = a w * (∏ i, n.scanIncidenceUnit w i (z i)) * n.empiricalPrimal w x := by
    apply Subtype.ext
    rw [show (h w x : ℂ) = (a w : ℂ) * m.normalizedTable n.prime w x from value w x,← table,← factors]
    change _ = (a w : ℂ) * ((∏ i, n.scanIncidenceUnit w i (z i) : n.place.A) : ℂ) *
      (n.scan.r.quarterFactor n.scan.z (spectra D b) w z * m.table w x)
    rw [show ((∏ i, n.scanIncidenceUnit w i (z i) : n.place.A) : ℂ) =
      ∏ i, n.scanIncidenceFactor w i (z i) from map_prod n.place.A.subtype _ _]
    ring
  have input : y = reduce n.place h := n.output.trans answer.symm
  calc
    y w x = n.place.reduce (h w x) := congrFun (congrFun input w) x
    _ = _ := by rw [lifted,map_mul,map_mul,map_prod]; rfl

end Holant.Many.Restart.EmpiricalScan.NormalModel
