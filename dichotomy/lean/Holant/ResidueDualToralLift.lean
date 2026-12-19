import Holant.ResidueToralLift

/-! Normalize the real magnitudes and keep the existing toral phases.
Every correction is a real unit at the residue place, so the same
correction works for the primal and conjugate tables. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Holant.Many.Restart.Fitted
open Channel Channel.Filtration Descent Pauli Cook.Directed
open Channel.Filtration.Physical (Input kind)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)] {v : Place k}
  {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I} {d : Data v pin X} {p b : ℕ}
  {L : Finset ℂ} [CharP k p] (m : Fitted d b L) (hp : p.Prime)

abbrev magnitudeDirections (w : W) := m.r.orderMagnitude v hp (m.w w) 0

abbrev magnitudeTable :=
  Local.act pin m.u (d.sites.pad (m.r.coordinatesAt (m.magnitudeDirections hp) m.t))

def primalMagnitude (w : W) (x : I w → D) : ℂ := m.r.multiplier (m.w w) 0 x

def phaseFactor (w : W) (i : I w) (x : D) : ℂ := (angleUnit ((m.t w i).val x))⁻¹

private theorem magnitude_real (w : W) (x : I w → D) :
    star (m.primalMagnitude w x) = m.primalMagnitude w x := by
  simp only [primalMagnitude,Pauli.Sites.Toral.multiplier,Pi.zero_apply,Submodule.coe_zero,
    angleUnit,Complex.ofReal_zero,zero_mul,Complex.exp_zero,Finset.prod_const_one,one_mul]
  exact Complex.conj_ofReal _

private theorem multiplier_split (w : W) (a t : Local.Directions (m.r.localDirections w)) (x : I w → D) :
    m.r.multiplier a t x = m.r.multiplier 0 t x * m.r.multiplier a 0 x := by
  simp [Pauli.Sites.Toral.multiplier,angleUnit]

private theorem correction_eq (w : W) (x : I w → D) :
    m.primalMagnitude w x ^ (-1 : ℤ) / power p (v.totalOrd hp (m.primalMagnitude w x ^ (-1 : ℤ))) =
      m.r.multiplier (m.magnitudeDirections hp w) (m.t w) x / m.r.multiplier (m.w w) (m.t w) x := by
  have nz : m.primalMagnitude w x ≠ 0 := m.r.multiplier_ne _ _ _
  have invOrd : v.totalOrd hp (m.primalMagnitude w x)⁻¹ = -v.totalOrd hp (m.primalMagnitude w x) := by
    have e := v.totalOrd_mul hp nz (inv_ne_zero nz)
    rw [mul_inv_cancel₀ nz,v.totalOrd_one] at e
    linarith
  rw [zpow_neg_one,invOrd,power_neg,m.multiplier_split w (m.magnitudeDirections hp w),
    m.multiplier_split w (m.w w),Pauli.Sites.Toral.orderMagnitude_multiplier]
  field_simp [primalMagnitude,nz,m.r.multiplier_ne,power_ne]
  exact mul_comm _ _

private theorem multiplier_correction (w : W) (x : I w → D) :
    (m.r.multiplier (m.magnitudeDirections hp w) (m.t w) (kind pin (m.r.refined pin) w x) /
      m.r.multiplier (m.w w) (m.t w) (kind pin (m.r.refined pin) w x)) * m.table w x =
      m.magnitudeTable hp w x := by
  let s := kind pin (m.r.refined pin) w x
  have e := m.represents w x
  have e' := m.r.paired_chart (m.magnitudeDirections hp) m.t m.c d.aligned m.preserves w x
  change Local.act pin m.u (d.chartInput m.r m.c) w x =
    m.r.chartFactor (m.magnitudeDirections hp) m.t m.c w s * m.magnitudeTable hp w x at e'
  have h := e'.symm.trans e
  change m.r.chartFactor (m.magnitudeDirections hp) m.t m.c w s * m.magnitudeTable hp w x =
    m.r.chartFactor m.w m.t m.c w s * m.table w x at h
  let c := m.c w / m.r.c w
  let pre := m.r.multiplier (m.w w) (m.t w) s
  let post := m.r.multiplier (m.magnitudeDirections hp w) (m.t w) s
  have hc : c ≠ 0 := div_ne_zero (m.nonzero w) (m.r.hc w)
  have hpost : post ≠ 0 := m.r.multiplier_ne _ _ _
  change c / post * m.magnitudeTable hp w x = c / pre * m.table w x at h
  change post / pre * m.table w x = m.magnitudeTable hp w x
  calc
    _ = (post / c) * (c / pre * m.table w x) := by rw [← mul_assoc,div_mul_div_cancel₀ hc]
    _ = (post / c) * (c / post * m.magnitudeTable hp w x) := congrArg ((post / c) * ·) h.symm
    _ = _ := by rw [← mul_assoc,div_mul_div_cancel₀ hc,div_self hpost,one_mul]

variable (hv : v.Rational p) (hm : Local.Admissible v L)
include hp hv hm

/-- The conjugate of the magnitude-normalized table has an integral lift
at the same place, even when the place is not invariant under conjugation.
The incidence weights in the assertion are exact nonzero residue units. -/
theorem entry_magnitude_lifts :
    ∃ (f g : Input v.A D I) (a : W → k) (H : ∀ w, I w → D → k),
      (∀ w, a w ≠ 0) ∧ (∀ w i j, H w i j ≠ 0) ∧
      (∀ w i j, H w i j = v.unitAt p (m.phaseFactor w i j)) ∧
      complexify v f = m.magnitudeTable hp ∧
      complexify v g = (fun w => star (m.magnitudeTable hp w)) ∧
      ∀ w x, (m.entry hp hv hm).answer w x =
        (a w * ∏ i, H w i (m.r.refined pin (Physical.edge pin w i) (x i))) * reduce v f w x := by
  let M (w : W) (x : I w → D) := (m.primalMagnitude w x)⁻¹
  have mag_ne (w : W) (x : I w → D) : M w x ≠ 0 := inv_ne_zero (m.r.multiplier_ne _ _ _)
  choose r hr using fun w x => hv (M w x) (mag_ne w x)
  choose U hU eU using fun w x => (hr w x).factor
  have unit (w : W) (s : I w → D) :
      (U w s : ℂ) = M w s / power p (v.totalOrd hp (M w s)) := by
    rw [v.totalOrd_has hp (mag_ne w s) (hr w s)]
    exact (eq_div_iff (power_ne p _)).mpr (by rw [mul_comm]; exact (eU w s).symm)
  have realUnit (w : W) (s : I w → D) : star (U w s : ℂ) = U w s := by
    rw [unit,star_div₀]
    have realPower (a : ℚ) : star (power p a) = power p a := by
      unfold power
      rw [← Complex.ofReal_natCast,← Complex.ofReal_log (Nat.cast_nonneg p),
        ← Complex.ofReal_ratCast,← Complex.ofReal_mul,← Complex.ofReal_exp]
      exact Complex.conj_ofReal _
    change star ((m.primalMagnitude w s)⁻¹) / star (power p _) =
      (m.primalMagnitude w s)⁻¹ / power p _
    rw [star_inv₀,m.magnitude_real,realPower]
  let f : Input v.A D I := fun w x => U w (kind pin (m.r.refined pin) w x) * (m.entry hp hv hm).h w x
  let g : Input v.A D I := fun w x => U w (kind pin (m.r.refined pin) w x) * (m.entry hp hv hm).dual w x
  let c (w : W) := m.c w / m.r.c w
  have c_ne (w : W) : c w ≠ 0 := div_ne_zero (m.nonzero w) (m.r.hc w)
  choose o ho using fun w => hv (c w) (c_ne w)
  have phase_ne (w : W) (i : I w) (j : D) : m.phaseFactor w i j ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  choose q hq using fun w i j => hv (m.phaseFactor w i j) (phase_ne w i j)
  have f_eq (w : W) (x : I w → D) : complexify v f w x = m.magnitudeTable hp w x := by
    let s := kind pin (m.r.refined pin) w x
    change (U w s : ℂ) * m.table w x = _
    rw [unit,show M w s = m.primalMagnitude w s ^ (-1 : ℤ) by rw [zpow_neg_one],m.correction_eq hp]
    exact m.multiplier_correction hp w x
  refine ⟨f,g,(fun w => v.unitAt p (c w)),(fun w i j => v.unitAt p (m.phaseFactor w i j)),
    (fun w => v.unitAt_ne_of_has hp (ho w)),(fun w i j => v.unitAt_ne_of_has hp (hq w i j)),
    (fun _ _ _ => rfl),(funext fun w => funext (f_eq w)),?_,?_⟩
  · funext w x
    let s := kind pin (m.r.refined pin) w x
    change (U w s : ℂ) * star (m.table w x) = star (m.magnitudeTable hp w x)
    rw [← f_eq w x]
    change (U w s : ℂ) * star (m.table w x) = star ((U w s : ℂ) * m.table w x)
    rw [star_mul,realUnit,mul_comm]
  · intro w x
    let s := kind pin (m.r.refined pin) w x
    have factors : m.factors w s = (c w * ∏ i, m.phaseFactor w i (s i)) * M w s := by
      have phase : m.r.multiplier 0 (m.t w) s = ∏ i, angleUnit ((m.t w i).val (s i)) := by
        simp only [Pauli.Sites.Toral.multiplier,Pi.zero_apply,Submodule.coe_zero,Finset.sum_const_zero,
          mul_zero,Real.exp_zero,Complex.ofReal_one,mul_one]
      change c w / m.r.multiplier (m.w w) (m.t w) s = _
      rw [m.multiplier_split w (m.w w) (m.t w),phase,div_eq_mul_inv,mul_inv]
      simp only [phaseFactor,M,primalMagnitude,Finset.prod_inv_distrib,mul_assoc]
    have phases := Place.Has.prod (s := Finset.univ) (fun i _ => hq w i (s i))
    have uread : v.unitAt p (M w s) = v.reduce (U w s) :=
      v.unitAt_eq _ (by rw [v.unique hp (hr w s)]; exact eU w s)
    change v.unitAt p (m.factors w s) * reduce v (m.entry hp hv hm).h w x =
      (v.unitAt p (c w) * ∏ i, v.unitAt p (m.phaseFactor w i (s i))) *
        v.reduce (U w s * (m.entry hp hv hm).h w x)
    rw [factors,Place.unitAt_mul_of_has hp ((ho w).mul phases) (hr w s),
      Place.unitAt_mul_of_has hp (ho w) phases,
      Place.unitAt_prod_of_has hp _ (fun i => q w i (s i)) (fun i => hq w i (s i)),uread,map_mul,mul_assoc]
    rfl

end Holant.Many.Restart.Fitted
