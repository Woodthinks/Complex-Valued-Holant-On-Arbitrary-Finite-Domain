import Holant.DescentUnit
import Holant.ChannelFlagPack
import Holant.ChannelFlagSmithTensor
import Holant.WeightTable

/-! The paired diagonal gauge, in the coordinates of an actual incidence graph. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent

open Finset
open scoped Classical
variable {k : Type} [Field k]
open Channel.Filtration Physical Weight
variable {C W D : Type} {I A : W → Type}

variable (pin : (Σ v, I v) ≃ C × Bool) (ℓ : C → D → D) (z : C → D → ℚ)
    [Fintype W] [Fintype C] [Fintype D] [∀ v, Fintype (I v)]

def change (p : ℕ) (c : C) (j : D) : ℂˣ :=
  Units.mk0 (power p (z c (ℓ c j))) (power_ne _ _)

def charge (u : W) (r : I u → D) : ℚ :=
  ∑ i : I u, let b := pin ⟨u,i⟩
    if b.2 then -(z b.1 (ℓ b.1 (r i))) else z b.1 (ℓ b.1 (r i))

omit [Fintype W] [Fintype C] [Fintype D] in
theorem charge_eq (P : Pattern C D I A) (u : W) (r : I u → D)
    (x : A u) (h : kind P.pin ℓ u r = P.tuple u x) :
    charge P.pin ℓ z u r = P.delta z ⟨u,x⟩ := by
  refine sum_congr rfl fun i _ => ?_
  have e : ℓ (P.pin ⟨u,i⟩).1 (r i) = P.label u i x := congrFun h i
  dsimp only
  rw [e]

omit [Fintype D] in
theorem product_change (p : ℕ) (x : Packed.Word C D) :
    (Smith.monomial (change ℓ z p) x : ℂˣ).val =
      ∏ u, power p (charge pin ℓ z u (layout pin D x u)) := by
  rw [Smith.monomial,← pin.prod_comp,Fintype.prod_sigma]
  change (Units.coeHom ℂ) _ = _
  rw [map_prod]
  refine prod_congr rfl fun u _ => ?_
  rw [map_prod,charge,power_sum]
  refine prod_congr rfl fun i _ => ?_
  cases h : (pin ⟨u,i⟩).2 <;> simp [change,layout,h,power_neg]

def offset (p : ℕ) (a : W → ℚ) (r : ℚ) (f : Input ℂ D I) : Input ℂ D I :=
  fun u j => power p (a u + charge pin ℓ z u j - r) * f u j

variable [DecidableEq C] [DecidableEq D]

omit [Fintype D] [DecidableEq C] [DecidableEq D] in
theorem product_offset (p : ℕ) {a : W → ℚ} (ha : ∑ u, a u = 0) (r : ℚ)
    (x : Packed.Word C D) :
    (Smith.monomial (change ℓ z p) x : ℂˣ).val =
      power p (Fintype.card W * r) * ∏ u,
        power p (a u + charge pin ℓ z u (layout pin D x u) - r) := by
  rw [product_change pin,← power_sum,← power_sum,← power_add,sum_sub_distrib,
    sum_add_distrib,ha,zero_add,sum_const,card_univ,nsmul_eq_mul,add_sub_cancel]

theorem offset_action (p : ℕ) {a : W → ℚ} (ha : ∑ u, a u = 0) (r : ℚ)
    (f : Input ℂ D I) :
    Packed.Orbit (pack pin f)
      (power p (Fintype.card W * r) • pack pin (offset pin ℓ z p a r f)) := by
  refine ⟨Smith.diag (change ℓ z p),funext fun x => ?_⟩
  rw [Smith.diag_act,product_offset pin ℓ z p ha r,Pi.smul_apply,smul_eq_mul,
    pack,pack]
  simp only [offset,prod_mul_distrib,mul_assoc]

end Holant.Descent
