import Holant.ClassicalRelations
import Holant.DescentPlace

/-! Dividing by a displayed normalization mass preserves the classical
family. When every nonzero denominator is a valuation unit, the same
division is valid in the residue field. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace Holant.ClassicalSum.Family
open scoped Classical
attribute [local instance] tupleSort

variable {σ I K : Type} {D : σ → Type} [∀ t, Fintype (D t)] [Fintype I] [Field K]
  {s : I → σ} (C : Family D)

theorem reciprocal {f : Tuple D s → ℂ} (h : C.has s f) :
    C.has s (fun x => (f x)⁻¹) := by
  let inverse : ℂ →*₀ ℂ := {
    toFun x := x⁻¹
    map_zero' := inv_zero
    map_one' := inv_one
    map_mul' := mul_inv }
  exact C.cone h (powerClosure_of_multiplicative (RingHom.id ℂ) (fun _ _ h => h) f inverse)

theorem integral_reciprocal (v : Descent.Place K) {f : Tuple D s → v.A}
    (hf : (C.integral v.A.subtype).has s f) (hv : ∀ x, v.reduce (f x) = 0 → f x = 0) :
    ∃ g : Tuple D s → v.A, (C.integral v.A.subtype).has s g ∧
      ∀ x, v.reduce (g x) = (v.reduce (f x))⁻¹ := by
  have hunit (x : Tuple D s) (hx : f x ≠ 0) : IsUnit (f x) := by
    rw [v.A.valuation_eq_one_iff]
    exact (v.unit_iff _).mp (mt (hv x) hx)
  let g (x : Tuple D s) : v.A := if hx : f x = 0 then 0 else ((hunit x hx).unit⁻¹ : v.Aˣ).val
  have prod (x : Tuple D s) (hx : f x ≠ 0) : f x * g x = 1 := by
    change f x * (if hh : f x = 0 then 0 else ((hunit x hh).unit⁻¹ : v.Aˣ).val) = 1
    rw [dite_eq_right hx]
    exact (congrArg (· * _) (hunit x hx).unit_spec.symm).trans (Units.val_inv _)
  have he : v.A.subtype ∘ g = fun x => (v.A.subtype (f x))⁻¹ := by
    funext x
    by_cases hx : f x = 0
    · simp [g,hx]
    · have hh := congrArg v.A.subtype (prod x hx)
      simp only [map_mul,map_one] at hh
      exact eq_inv_of_mul_eq_one_right hh
  refine ⟨g,?_,fun x => ?_⟩
  · change C.has s (v.A.subtype ∘ g)
    rw [he]
    exact C.reciprocal hf
  · by_cases hx : f x = 0
    · simp [g,hx]
    · have hh := congrArg v.reduce (prod x hx)
      simp only [map_mul,map_one] at hh
      exact eq_inv_of_mul_eq_one_right hh

theorem residue_div_units (v : Descent.Place K) {f g : Tuple D s → v.A}
    (hf : (C.integral v.A.subtype).has s f) (hg : (C.integral v.A.subtype).has s g)
    (unit : ∀ x, v.reduce (g x) = 0 → g x = 0) :
    C.residue v.A.subtype v.reduce s (fun x => v.reduce (f x) / v.reduce (g x)) := by
  obtain ⟨u,hu,eq⟩ := C.integral_reciprocal v hg unit
  refine ⟨fun x => f x * u x,(C.integral v.A.subtype).mul hf hu,?_⟩
  funext x
  rw [Function.comp_apply,map_mul,eq,div_eq_mul_inv]

end Holant.ClassicalSum.Family
