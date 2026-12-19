import Holant.ScalarIdentical

/-! Local phase factors.  A powered probe evaluates on each lift as a
product of unary entries times a controlled residual factor. Taking
the quotient by the baseline eliminates all unary entries. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Holant.PhaseFlow.Local
open Finset
open scoped Classical
variable {E X : Type} {L : E → Type} [Fintype E] [Fintype X] [∀ e,Fintype (L e)]
    (a : ∀ e, X → L e)

variable {B Ω : Type} [Fintype B] [Fintype Ω] {d : ℕ} {n : Option X → X → ℕ}
    {a : ∀ e,X → L e} (F : (double a).Cover (together n) B Ω)
variable {k : Type} [Field k] {v : Descent.Place k}

omit [(e : E) → Fintype (L e)] in
theorem powered (h : Samples a d n) (f : X → Unit v) (m : ℕ)
    (u : ∀ z : Ω × E, L z.2 → ℂ) (κ : Option X → B → ℂ)
    (hc : ∀ t b, (F.cost (signed f) t b).read ^ m =
      (∏ z, u z (F.labels t b z)) * κ t b) (x : X) :
    (pairing f (Incidence.integral (n (some x)) - Incidence.integral (n none))).read ^ (Fintype.card Ω*m) =
      (∏ b, κ (some x) b) / ∏ b, κ none b := by
  let H := ∏ b,∏ z, u z (F.labels none b z)
  have he (t : Option X) :
      (pairing f (Incidence.integral (n t) - Incidence.integral (n none))).read ^
        (Fintype.card Ω*m) = H * ∏ b, κ t b := by
    let y := pairing f (Incidence.integral (n t) - Incidence.integral (n none))
    have ep : y.read ^ Fintype.card Ω = (Fintype.card Ω • y).read := by
      have b := Unit.read_zsmul (Fintype.card Ω : ℤ) y
      simpa only [natCast_zsmul,zpow_natCast] using b.symm
    change y.read ^ _ = _
    rw [pow_mul,ep]
    unfold y
    rw [← sample_cost F f t,Unit.read_sum,← prod_pow]
    simp only [hc,prod_mul_distrib]
    rw [same F h t u]
  have hz := he none
  rw [sub_self,map_zero,Unit.read_zero,one_pow] at hz
  rw [he]
  have hn : ∏ b, κ none b ≠ 0 := right_ne_zero_of_mul (hz.symm.trans_ne one_ne_zero)
  apply (eq_div_iff hn).mpr
  rw [mul_right_comm,← hz,one_mul]

omit [(e : E) → Fintype (L e)] in
theorem absorb (h : Samples a d n) (f : X → Unit v) :
    ∃ (c : Unit v) (u : ∀ e,L e → Unit v), ∀ x,
      (c.read * (∏ e, (u e (a e x)).read)) * (f x).read =
        (pairing f (Incidence.integral (n (some x)) - Incidence.integral (n none))).read := by
  obtain ⟨c,w,hw⟩ := h.resolve _ f
  refine ⟨-c,fun e j => -w e j,fun x => ?_⟩
  rw [← Unit.read_sum (fun e => -w e (a e x)),← Unit.read_add,← Unit.read_add]
  apply congrArg Unit.read
  rw [sum_neg_distrib,hw x]
  abel

end Holant.PhaseFlow.Local
