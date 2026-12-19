import Holant.ChannelFlagOrderLinear
import Holant.ChannelFlagUnitModel

/-!
Rational costs of the fitted chart lie in the weight variation space.
Only the displayed tuple scalars require rational orders. The two sets
of auxiliary factors used in the fit can be arbitrary complex numbers.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Holant.Pauli.Sites.Toral

open Holant.Pauli.Torus Matrix Channel Cook.Directed Conditional Change Assembly Gauge
open Change.Torus Holant.Cartan Finset Channel.Filtration.Local
open Descent Channel.Filtration.Physical
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {A : Cook.Directed.Bundle C} {S : Set (Gate A D)}
  [Fintype V]
  {I : V → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [Nonempty D] {N : Sites S I (fun _ => D)}
  (r : N.Toral) (pin : (Σ s,I s) ≃ C × Bool)
  {k : Type} [Field k] (v : Place k) {p : ℕ} [CharP k p] (hp : p.Prime)
  (w t : ∀ s, Directions (r.localDirections s)) (c : V → ℂ) (hc : ∀ s,c s ≠ 0)

include hc in
theorem chartFactor_order :
    Weight.lift (fun x : (Σ s,r.tuples s) =>
      v.totalOrd hp (r.chartFactor w t c x.1 ((r.P pin).tuple x.1 x.2))) ∈
      Weight.Pattern.variations r.values := by
  intro s
  let a := v.totalOrd hp (c s / r.c s)
  let d : I s → D → ℝ := fun i =>
    -((v.realLinear hp Complex.I ∘ (t s i).val) + (v.realLinear hp (1/2) ∘ (w s i).val))
  have hd (i : I s) : d i ∈ r.localDirections s i :=
    (r.localDirections s i).neg_mem ((r.localDirections s i).add_mem
      (r.linear_direction (t s) i _) (r.linear_direction (w s) i _))
  refine ⟨(a:ℝ),fun i x => d i ((r.P pin).tuple s x i),
    fun i => ⟨d i ∘ r.a ⟨s,i⟩,hd i,rfl⟩,?_⟩
  funext x
  rw [Pi.add_apply,Finset.sum_apply]
  change (a:ℝ) + ∑ i, d i ((r.P pin).tuple s x i) =
    (v.totalOrd hp (r.chartFactor w t c s ((r.P pin).tuple s x)) : ℝ)
  rw [chartFactor,v.totalOrd_div hp (div_ne_zero (hc s) (r.hc s)) (r.multiplier_ne _ _ _),
    Rat.cast_sub,r.multiplier_order v hp]
  simp only [a,d,Pi.neg_apply,Pi.add_apply,Function.comp_apply,Finset.sum_neg_distrib,sub_eq_add_neg]

include hc in
theorem cost_of_orders {a : Input ℂ D I}
    (ha : ∀ s (x : r.tuples s), v.ord p (a s ((r.P pin).tuple s x)) =
      v.totalOrd hp (r.chartFactor w t c s ((r.P pin).tuple s x))) :
    Weight.lift (costs v p (r.P pin) a) ∈ Weight.Pattern.variations r.values := by
  have he : costs v p (r.P pin) a = fun x : (Σ s,r.tuples s) =>
      v.totalOrd hp (r.chartFactor w t c x.1 ((r.P pin).tuple x.1 x.2)) :=
    funext fun x => ha x.1 x.2
  rw [he]
  exact r.chartFactor_order pin v hp w t c hc

include hc hp in
theorem chartFactor_cost
    (ha : ∀ s (x : r.tuples s), IsAlgebraic ℚ (r.chartFactor w t c s ((r.P pin).tuple s x))) :
    Weight.lift (costs v p (r.P pin) (r.chartFactor w t c)) ∈ Weight.Pattern.variations r.values :=
  r.cost_of_orders pin v hp w t c hc fun s x =>
    (v.totalOrd_alg hp (r.chartFactor_ne w t c hc s _) (ha s x)).symm

end Holant.Pauli.Sites.Toral
