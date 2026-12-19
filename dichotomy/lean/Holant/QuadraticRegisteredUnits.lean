import Holant.QuadraticProbeGauss
import Holant.QuadraticMixedPhase

/-! A nonzero product of pulled registered quadratic factors has a
valuation-unit contraction when its live local coefficients are units. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace Holant.Quadratic
open Finset
open scoped Classical

variable {G ι k : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [Field k]
  {A : ι → Type} [∀ i, AddCommGroup (A i)]
  (p : ∀ i, G →+ A i) (v : ∀ i, A i → ℂ) (ν : Descent.Place k)

theorem product_chart_units (hG : (Fintype.card G : k) ≠ 0)
    (hc : ∀ i, ∃ y, Chart (v i) y)
    (hu : ∀ i x, v i x ≠ 0 →
      ν.A.valuation (v i x) = 1 ∧ ν.A.valuation (star (v i x)) = 1)
    (h : (∑ z, ∏ i, v i (p i z)) ≠ 0) :
    ν.A.valuation (∑ z, ∏ i, v i (p i z)) = 1 ∧
      ν.A.valuation (star (∑ z, ∏ i, v i (p i z))) = 1 := by
  obtain ⟨y,_,hy⟩ := exists_ne_zero_of_sum_ne_zero h
  have hl (i : ι) : v i (p i y) ≠ 0 := prod_ne_zero_iff.mp hy i (mem_univ _)
  have ht (i : ι) : Chart (v i ∘ p i) y := by
    obtain ⟨z,T⟩ := hc i
    exact Chart.pull (p i) (T.recenter (hl i))
  let T := Chart.product ht
  let : Fintype T.H := Fintype.ofFinite _
  have he : (∑ z, ∏ i, v i (p i z)) = (∏ i, v i (p i y)) * T.phase.gauss := T.sum
  have hs : T.phase.gauss ≠ 0 := right_ne_zero_of_mul (he ▸ h)
  have hd : Fintype.card T.H ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card (α := T.H), ← Nat.card_eq_fintype_card (α := G)]
    exact T.H.card_addSubgroup_dvd_card
  have hcard : (Fintype.card T.H : k) ≠ 0 := divisor_unit hG hd
  constructor
  · rw [he,map_mul,map_prod,T.phase.gauss_unit_at ν hcard hs,mul_one]
    exact prod_eq_one (fun i _ => (hu i _ (hl i)).1)
  · rw [he,star_mul',star_prod,map_mul,map_prod,T.phase.gauss_star_unit_at ν hcard hs,mul_one]
    exact prod_eq_one (fun i _ => (hu i _ (hl i)).2)

namespace Mixed
attribute [local instance] portFinite portGroup

variable {v n : ℕ} {r : Fin v → ℕ} (w : Wiring r n)
  {D : Fin n → Type} [∀ i, Fintype (D i)] [∀ i, AddCommGroup (D i)]
  (q : ∀ a, State w D a → ℂ)
  {k : Type} [Field k] (ν : Descent.Place k)

theorem eval_units (hD : ∀ i, (Fintype.card (D i) : k) ≠ 0)
    (hc : ∀ a, ∃ y, Chart (q a) y)
    (hu : ∀ a x, q a x ≠ 0 → ν.A.valuation (q a x) = 1 ∧ ν.A.valuation (star (q a x)) = 1)
    (h : eval w q ≠ 0) : ν.A.valuation (eval w q) = 1 ∧ ν.A.valuation (star (eval w q)) = 1 := by
  have hn : (Fintype.card (∀ i, D i) : k) ≠ 0 := by
    rw [Fintype.card_pi,Nat.cast_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hD i
  exact product_chart_units (linear w (D := D)) q ν hn hc hu h

end Mixed
end Holant.Quadratic
