import Holant.ChannelFlagValuedChart

/-! The units retained by the valuation correction factor over the
physical incidences. Each local factor and its inverse survive in the
residue field. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Descent.Place
open scoped Classical

variable {k : Type} [Field k] {p : ℕ} [CharP k p] {v : Place k} (hp : p.Prime)
include hp

theorem unitAt_ne_of_has {z : ℂ} {q : ℚ} (h : v.Has p z q) : v.unitAt p z ≠ 0 := by
  obtain ⟨u,hu,he⟩ := h.factor
  exact (v.unitAt_eq u (by rwa [v.unique hp h])).trans_ne hu

theorem unitAt_mul_of_has {x y : ℂ} {q r : ℚ} (hx : v.Has p x q) (hy : v.Has p y r) :
    v.unitAt p (x*y) = v.unitAt p x * v.unitAt p y := by
  obtain ⟨a,_,ha⟩ := hx.factor
  obtain ⟨b,_,hb⟩ := hy.factor
  have h : x*y = power p (v.ord p (x*y)) * ((a*b : v.A) : ℂ) := by
    rw [v.unique hp (hx.mul hy),power_add]
    exact (congrArg₂ (· * ·) ha hb).trans (mul_mul_mul_comm _ _ _ _)
  rw [v.unitAt_eq _ h,v.unitAt_eq _ (by rwa [v.unique hp hx]),
    v.unitAt_eq _ (by rwa [v.unique hp hy]),map_mul]

theorem unitAt_prod_of_has {J : Type} [Fintype J] (f : J → ℂ) (q : J → ℚ)
    (h : ∀ j, v.Has p (f j) (q j)) : v.unitAt p (∏ j,f j) = ∏ j,v.unitAt p (f j) := by
  choose u _ hu using fun j => (h j).factor
  have ht := Has.prod (s := Finset.univ) (fun j _ => h j)
  have he : ∏ j, f j = power p (v.ord p (∏ j, f j)) * ((∏ j,u j : v.A) : ℂ) := by
    rw [v.unique hp ht,power_sum,show ((∏ j,u j : v.A) : ℂ) = ∏ j,(u j : ℂ) from
      map_prod v.A.subtype u _,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => hu j
  rw [v.unitAt_eq _ he,map_prod]
  exact Finset.prod_congr rfl fun j _ =>
    (v.unitAt_eq (u j) (by rw [v.unique hp (h j)]; exact hu j)).symm

end Holant.Descent.Place

namespace Holant.Many.Restart.Fitted
open Channel Channel.Filtration Descent Pauli Cook.Directed
open Channel.Filtration.Physical (Input)
open scoped Classical

variable {C D W k : Type} {I : W → Type} [Field k] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Nonempty D] [Fintype W] [DecidableEq W]
  [∀ u, Fintype (I u)] [∀ u, DecidableEq (I u)] {v : Place k}
  {pin : (Σ u,I u) ≃ C × Bool} {X : Input v.A D I}
  {d : Data v pin X} {p b : ℕ} {M : Finset ℂ} [CharP k p]
  (m : Fitted d b M) (hp : p.Prime) (hv : v.Rational p)
  (hM : Local.Admissible v M)

def incidenceFactor (w : W) (i : I w) (x : D) : ℂ :=
  (angleUnit ((m.t w i).val x) * (Real.exp ((1/2 : ℝ) * (m.w w i).val x) : ℂ))⁻¹

theorem incidenceFactor_ne (w : W) (i : I w) (x : D) : m.incidenceFactor w i x ≠ 0 :=
  inv_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (by simp))

theorem factors_prod (w : W) (x : I w → D) :
    m.factors w x = (m.c w / m.r.c w) * ∏ i, m.incidenceFactor w i (x i) := by
  change m.r.chartFactor m.w m.t m.c w x = _
  rw [Pauli.Sites.Toral.chartFactor, Pauli.Sites.Toral.multiplier, div_eq_mul_inv,
    Finset.mul_sum, Real.exp_sum, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp only [incidenceFactor, Finset.prod_inv_distrib]

include hp hv in
theorem residue_incidence_factors :
    ∃ (a : W → k) (H : ∀ w, I w → D → k), (∀ w, a w ≠ 0) ∧ (∀ w i x, H w i x ≠ 0) ∧
      ∀ w x, v.unitAt p (m.factors w x) = a w * ∏ i, H w i (x i) := by
  let a (w : W) := v.unitAt p (m.c w / m.r.c w)
  let H (w : W) (i : I w) (x : D) := v.unitAt p (m.incidenceFactor w i x)
  choose q hq using fun w => hv (m.c w / m.r.c w) (div_ne_zero (m.nonzero w) (m.r.hc w))
  choose r hr using fun w i x => hv (m.incidenceFactor w i x) (m.incidenceFactor_ne w i x)
  refine ⟨a,H,fun w => Place.unitAt_ne_of_has hp (hq w),fun w i x => Place.unitAt_ne_of_has hp (hr w i x),?_⟩
  intro w x
  have h := Place.Has.prod (s := Finset.univ) (fun i _ => hr w i (x i))
  rw [m.factors_prod,Place.unitAt_mul_of_has hp (hq w) h,
    Place.unitAt_prod_of_has hp (fun i => m.incidenceFactor w i (x i)) (fun i => r w i (x i)) (fun i => hr w i (x i))]

theorem entry_answer_factored :
    ∃ (a : W → k) (H : ∀ w, I w → D → k), (∀ w, a w ≠ 0) ∧ (∀ w i x, H w i x ≠ 0) ∧
      ∀ w x, (m.entry hp hv hM).answer w x =
        (a w * ∏ i, H w i (m.r.refined pin (Physical.edge pin w i) (x i))) *
          reduce v (m.entry hp hv hM).h w x := by
  obtain ⟨a,H,ha,hH,hq⟩ := m.residue_incidence_factors hp hv
  exact ⟨a,H,ha,hH,fun w x => congrArg (· * reduce v (m.entry hp hv hM).h w x)
    (hq w (Physical.kind pin (m.r.refined pin) w x))⟩

end Holant.Many.Restart.Fitted
