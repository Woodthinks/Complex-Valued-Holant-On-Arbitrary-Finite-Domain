import Holant.ChannelFlagOrderExtension
import Holant.EmpiricalScale

/-! Phase and magnitude exponents give rational-linear order functions. -/

set_option autoImplicit false
noncomputable section

namespace Holant.Descent.Place
open Finset
variable {k : Type} [Field k] (v : Place k) {p : ℕ} [CharP k p] (hp : p.Prime)

theorem totalOrd_prod {ι : Type} {s : Finset ι} {f : ι → ℂ} (h : ∀ i ∈ s,f i ≠ 0) :
    v.totalOrd hp (∏ i ∈ s, f i) = ∑ i ∈ s, v.totalOrd hp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [totalOrd_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s,f i ≠ 0 := fun i hi => h i (mem_insert_of_mem hi)
    rw [prod_insert ha,sum_insert ha,
      v.totalOrd_mul hp (h a (mem_insert_self ..)) (prod_ne_zero_iff.mpr hs),ih hs]

theorem totalOrd_height (x : ℝ) :
    (v.totalOrd hp (Real.exp (1/2 * x) : ℂ) : ℝ) = v.realLinear hp (1/2) x := by
  rw [Complex.ofReal_exp,v.totalOrd_exp hp,realLinear_apply]
  simp [mul_comm]

end Holant.Descent.Place

namespace Holant.Pauli.Sites.Toral
open Holant.Pauli.Torus Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Change.Torus Holant.Cartan Finset Channel.Filtration.Local
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Nonempty D] {N : Sites S I (fun _ => D)}
  (r : N.Toral)
  {k : Type} [Field k] (v : Descent.Place k) {p : ℕ} [CharP k p] (hp : p.Prime)

theorem multiplier_order {s : V} (w t : Directions (r.localDirections s)) (x : I s → D) :
    (v.totalOrd hp (r.multiplier w t x) : ℝ) =
      ∑ i, (v.realLinear hp Complex.I ((t i).val (x i)) +
        v.realLinear hp (1/2) ((w i).val (x i))) := by
  have h : ∀ i ∈ univ, angleUnit ((t i).val (x i)) ≠ 0 := fun _ _ => Complex.exp_ne_zero _
  have h₁ : (Real.exp (1/2 * ∑ i,(w i).val (x i)) : ℂ) ≠ 0 := by simp
  rw [multiplier,v.totalOrd_mul hp (prod_ne_zero_iff.mpr h) h₁,
    v.totalOrd_prod hp h,Rat.cast_add,Rat.cast_sum,
    v.totalOrd_height hp,map_sum,Finset.sum_add_distrib]
  simp only [angleUnit,Descent.Place.totalOrd_exp,Descent.Place.realLinear_apply]

theorem linear_direction {s : V} (w : Directions (r.localDirections s)) (i : I s)
    (φ : ℝ →ₗ[ℚ] ℝ) : (φ ∘ (w i).val) ∈ r.localDirections s i :=
  rational_tangent ((r.L.spot s).one_mem i) ((r.L.spot s).mul i) (w i).property φ

end Holant.Pauli.Sites.Toral
