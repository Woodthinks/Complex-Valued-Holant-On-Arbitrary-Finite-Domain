import Holant.ChannelFlagSmithTensor
import Holant.ChannelFlagSmithOrder
import Mathlib.Algebra.Order.Group.Units

/-!
# Real weights detecting diagonal valuations

Only finitely many products of diagonal entries occur. A single
additive functional realizes all of their valuation signs. Inverse
dual slots contribute exactly the negative of the primal weight.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

open Finset Matrix
open scoped Classical

variable {K D R : Type} [Field K] [Fintype D] [DecidableEq D] [CommRing R]

open Packed
open Physical (Group)

variable {C : Type} [Fintype C] [DecidableEq C]


open Additive

variable (A : ValuationSubring K)

def valUnit : Kˣ →* A.ValueGroupˣ := Units.map A.valuation.toMonoidHom

omit [Fintype D] [DecidableEq D] [DecidableEq C] in
theorem char_weight {G : Type} [CommGroup G] (v : Kˣ →* G) (f : Additive G →+ ℝ)
    (u : C → D → Kˣ) (x : Word C D) :
    weight (fun c i => f (ofMul (v (u c i)))) x = f (ofMul (v (monomial u x))) := by
  rw [← monomial_map,monomial,ofMul_prod,map_sum]
  refine sum_congr rfl fun i _ => ?_
  cases h : i.2 <;> simp [signed]

omit [Fintype D] [DecidableEq D] [DecidableEq C] in
theorem neg_weight (w : C → D → ℝ) (x : Word C D) : weight (-w) x = -weight w x := by
  rw [weight,weight,← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : i.2 <;> simp [signed]

omit [DecidableEq D] in
theorem realize_signs (u : C → D → Kˣ) :
    ∃ w : C → D → ℝ, ∀ x : Word C D,
      (1 < A.valuation ((monomial u x : Kˣ) : K) → 0 < weight w x) ∧
      (A.valuation ((monomial u x : Kˣ) : K) < 1 → weight w x < 0) ∧
      (A.valuation ((monomial u x : Kˣ) : K) = 1 → weight w x = 0) := by
  let m := fun x : Word C D => ofMul (valUnit A (monomial u x))
  obtain ⟨f,hf⟩ := signs (univ.image m)
  refine ⟨fun c i => f (ofMul (valUnit A (u c i))),fun x => ?_⟩
  rw [char_weight]
  have h := hf (m x) (mem_image_of_mem _ (mem_univ _))
  refine ⟨h.1,h.2,fun e => ?_⟩
  have he : valUnit A (monomial u x) = 1 := Units.ext e
  rw [he,ofMul_one,map_zero]


end Smith

end Holant.Channel.Filtration