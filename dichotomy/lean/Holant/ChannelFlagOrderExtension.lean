import Holant.DescentUnit
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.LinearMap.Rat

/-! Extending a rational order character across nonalgebraic complex factors. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Descent.Place

open scoped Classical
variable {k : Type} [Field k] (v : Place k)

/-- Logarithms of elements whose valuation has a rational exponent. -/
def logs (p : ℕ) : AddSubgroup ℂ where
  carrier := {z | ∃ q, v.Has p (Complex.exp z) q}
  zero_mem' := ⟨0,by simp [Has,power_zero]⟩
  add_mem' := by
    rintro a b ⟨q,h⟩ ⟨r,g⟩
    exact ⟨q+r,by rw [Complex.exp_add]; exact h.mul g⟩
  neg_mem' := by
    rintro a ⟨q,h⟩
    exact ⟨-q,by rw [Complex.exp_neg]; exact h.inv⟩

variable {p : ℕ} [CharP k p] (hp : p.Prime)

include hp in
theorem logs_extension : ∃ L : ℂ →+ ℚ, ∀ z q, v.Has p (Complex.exp z) q → L z = q := by
  let f : v.logs p →+ ℚ := {
    toFun z := v.ord p (Complex.exp z.val)
    map_zero' := v.unique hp (by simp [Has,power_zero])
    map_add' := by
      intro x y
      apply v.unique hp
      change v.Has p (Complex.exp (x.val + y.val)) _
      rw [Complex.exp_add]
      exact (v.value (show ∃ q, v.Has p (Complex.exp x.val) q from x.property).choose_spec).mul
        (v.value (show ∃ q, v.Has p (Complex.exp y.val) q from y.property).choose_spec) }
  obtain ⟨L,hL⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom
    (v.logs p).subtype (fun _ _ e => Subtype.ext e) f
  refine ⟨L,fun z q h => ?_⟩
  let x : v.logs p := ⟨z,q,h⟩
  exact (DFunLike.congr_fun hL x).trans (v.unique hp h)

/-- A rational-linear extension on additive logarithms. -/
def logOrder : ℂ →+ ℚ := (v.logs_extension hp).choose

theorem logOrder_has {z : ℂ} {q : ℚ} (h : v.Has p (Complex.exp z) q) :
    v.logOrder hp z = q := (v.logs_extension hp).choose_spec z q h

/-- A group character on nonzero scalars agreeing with all rational orders. -/
def totalOrd (x : ℂ) : ℚ := v.logOrder hp (Complex.log x)

theorem totalOrd_exp (z : ℂ) : v.totalOrd hp (Complex.exp z) = v.logOrder hp z := by
  unfold totalOrd
  rw [← sub_eq_zero, ← map_sub]
  apply v.logOrder_has hp
  simp [Has,Complex.exp_sub,Complex.exp_log,Complex.exp_ne_zero,power_zero]

theorem totalOrd_has {x : ℂ} {q : ℚ} (hx : x ≠ 0) (h : v.Has p x q) :
    v.totalOrd hp x = q := by
  exact v.logOrder_has hp (by rw [Complex.exp_log hx]; exact h)

theorem totalOrd_alg {x : ℂ} (hx : x ≠ 0) (h : IsAlgebraic ℚ x) :
    v.totalOrd hp x = v.ord p x :=
  v.totalOrd_has hp hx (v.order hp hx h)

theorem totalOrd_mul {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.totalOrd hp (x*y) = v.totalOrd hp x + v.totalOrd hp y := by
  have h := v.totalOrd_exp hp (Complex.log x + Complex.log y)
  rwa [Complex.exp_add,Complex.exp_log hx,Complex.exp_log hy,map_add] at h

theorem totalOrd_div {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
    v.totalOrd hp (x/y) = v.totalOrd hp x - v.totalOrd hp y := by
  have h := v.totalOrd_exp hp (Complex.log x - Complex.log y)
  rwa [Complex.exp_sub,Complex.exp_log hx,Complex.exp_log hy,map_sub] at h

theorem totalOrd_one : v.totalOrd hp 1 = 0 := by simp [totalOrd]

def orderHom : Additive ℂˣ →+ ℚ where
  toFun x := v.totalOrd hp (x.toMul : ℂ)
  map_zero' := v.totalOrd_one hp
  map_add' x y := v.totalOrd_mul hp x.toMul.ne_zero y.toMul.ne_zero

/-- Real-linear argument of the exponential, followed by an additive rational order. -/
def realLinear (a : ℂ) : ℝ →ₗ[ℚ] ℝ := AddMonoidHom.toRatLinearMap {
  toFun x := (v.logOrder hp ((x:ℂ)*a) : ℝ)
  map_zero' := by simp
  map_add' := by intro x y; simp [add_mul] }

theorem realLinear_apply (a : ℂ) (x : ℝ) :
    v.realLinear hp a x = (v.logOrder hp ((x:ℂ)*a) : ℝ) := rfl

end Holant.Descent.Place
