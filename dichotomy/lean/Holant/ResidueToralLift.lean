import Holant.ChannelFlagOrderLinear
import Holant.ResidueIncidenceUnits

/-! Normalizing the tuple factors by their orders is itself a toral
deformation. Thus the lifted input for a residue computation still
comes from allowed complex tensors. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
noncomputable section

namespace Holant.Pauli.Sites.Toral
open Cook.Directed Channel.Filtration.Local

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [Nonempty D] [Fintype W] [∀ w, Fintype (I w)] [∀ w, DecidableEq (I w)]
  {A : Bundle C} {S : Set (Gate A D)} {N : Sites S I (fun _ => D)}
  (r : N.Toral) (v : Descent.Place k) {p : ℕ} [CharP k p] (hp : p.Prime)
  {w : W} (m t : Directions (r.localDirections w))

def orderMagnitude : Directions (r.localDirections w) :=
  fun i => (2 * Real.log p : ℝ) •
    (⟨v.realLinear hp Complex.I ∘ (t i).val,r.linear_direction t i _⟩ +
      ⟨v.realLinear hp (1/2) ∘ (m i).val,r.linear_direction m i _⟩)

theorem orderMagnitude_multiplier (x : I w → D) :
    r.multiplier (r.orderMagnitude v hp m t) 0 x =
      Descent.power p (v.totalOrd hp (r.multiplier m t x)) := by
  have hsum : (1/2 : ℝ) * ∑ i, (r.orderMagnitude v hp m t i).val (x i) =
      (v.totalOrd hp (r.multiplier m t x) : ℝ) * Real.log p := by
    rw [r.multiplier_order v hp m t x]
    change (1/2 : ℝ) * ∑ i, (2 * Real.log p) *
      (v.realLinear hp Complex.I ((t i).val (x i)) +
        v.realLinear hp (1/2) ((m i).val (x i))) = _
    rw [← Finset.mul_sum]
    ring
  rw [multiplier,hsum,Descent.power,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_ratCast,
    Complex.ofReal_log (Nat.cast_nonneg p),Complex.ofReal_natCast]
  simp only [Pi.zero_apply,Submodule.coe_zero,Pi.zero_apply,Channel.angleUnit,Complex.ofReal_zero,
    zero_mul,Complex.exp_zero,Finset.prod_const_one,one_mul]

end Holant.Pauli.Sites.Toral

namespace Holant.Many.Restart.Fitted
open Channel.Filtration Descent
open Channel.Filtration.Physical (Input kind)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] {v : Place k}
  {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I} {d : Data v pin X} {p b : ℕ}
  {L : Finset ℂ} [CharP k p] (m : Fitted d b L) (hp : p.Prime)

abbrev normalizedDirections (w : W) := m.r.orderMagnitude v hp (m.w w) (m.t w)

abbrev normalizedTable :=
  Local.act pin m.u (d.sites.pad (m.r.coordinatesAt (m.normalizedDirections hp) 0))

variable (hv : v.Rational p) (hm : Local.Admissible v L)

include hp hv in
theorem order_of_factor (w : W) (x : I w → D) :
    v.ord p (m.factors w x) = v.totalOrd hp (m.c w / m.r.c w) -
      v.totalOrd hp (m.r.multiplier (m.w w) (m.t w) x) := by
  obtain ⟨q,hq⟩ := hv _ (m.live w x)
  rw [← v.totalOrd_has hp (m.live w x) (v.value hq)]
  exact v.totalOrd_div hp (div_ne_zero (m.nonzero w) (m.r.hc w)) (m.r.multiplier_ne _ _ _)

include hp hv in
theorem normalized_factor (w : W) (x : I w → D) :
    m.factors w x / power p (v.ord p (m.factors w x)) =
      ((m.c w / m.r.c w) / power p (v.totalOrd hp (m.c w / m.r.c w))) *
        ((m.r.multiplier (m.normalizedDirections hp w) 0 x) /
          m.r.multiplier (m.w w) (m.t w) x) := by
  rw [m.order_of_factor hp hv,m.r.orderMagnitude_multiplier, power_sub]
  change ((_ / _) / (_ / _)) = _
  field_simp [m.r.multiplier_ne _ _ _,power_ne]

include hp hv in
theorem entry_toral_lift :
    ∃ (a : W → v.A) (h : Input v.A D I),
      (∀ w, v.reduce (a w) ≠ 0) ∧
      reduce v h = (m.entry hp hv hm).answer ∧
      ∀ w x, complexify v h w x = (a w : ℂ) * m.normalizedTable hp w x := by
  let c (w : W) := m.c w / m.r.c w
  have hc (w : W) : c w ≠ 0 := div_ne_zero (m.nonzero w) (m.r.hc w)
  choose q hq using fun w => hv (c w) (hc w)
  choose a ha hea using fun w => (hq w).factor
  have ac (w : W) : c w / power p (v.totalOrd hp (c w)) = (a w : ℂ) := by
    rw [v.totalOrd_has hp (hc w) (hq w),div_eq_iff (power_ne p _),mul_comm]
    exact hea w
  choose u hu heu using fun w x => (v.value ((hv _ (m.live w x)).choose_spec)).factor
  let h : Input v.A D I := fun w x => u w (kind pin (m.r.refined pin) w x) * (m.entry hp hv hm).h w x
  refine ⟨a,h,ha,?_,?_⟩
  · funext w x
    change v.reduce (u w _ * (m.entry hp hv hm).h w x) = v.unitAt p (m.factors w _) * _
    rw [map_mul,v.unitAt_eq _ (heu _ _)]
    rfl
  · intro w x
    let s := kind pin (m.r.refined pin) w x
    have e := m.represents w x
    have e' := m.r.paired_chart (m.normalizedDirections hp) 0 m.c d.aligned m.preserves w x
    have hunit : (u w s : ℂ) = m.factors w s / power p (v.ord p (m.factors w s)) := by
      symm
      rw [div_eq_iff (power_ne p _),mul_comm]
      exact heu w s
    change (u w s : ℂ) * m.table w x = (a w : ℂ) * m.normalizedTable hp w x
    rw [hunit,m.normalized_factor hp hv,ac]
    have hcompare : m.r.multiplier (m.normalizedDirections hp w) 0 s /
        m.r.multiplier (m.w w) (m.t w) s * m.table w x = m.normalizedTable hp w x := by
      change _ = m.r.chartFactor m.w m.t m.c w s * m.table w x at e
      change _ = m.r.chartFactor (m.normalizedDirections hp) 0 m.c w s * m.normalizedTable hp w x at e'
      change Local.act pin m.u (d.chartInput m.r m.c) w x = _ at e'
      rw [e'] at e
      change c w / m.r.multiplier (m.normalizedDirections hp w) 0 s * m.normalizedTable hp w x =
        c w / m.r.multiplier (m.w w) (m.t w) s * m.table w x at e
      field_simp [m.r.multiplier_ne _ _ _] at e ⊢
      exact mul_left_cancel₀ (hc w) (by simpa only [mul_left_comm,mul_comm,mul_assoc] using e.symm)
    rw [mul_assoc,hcompare]

end Holant.Many.Restart.Fitted
