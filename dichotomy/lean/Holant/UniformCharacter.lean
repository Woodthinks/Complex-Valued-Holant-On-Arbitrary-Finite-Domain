import Holant.ChannelFlagPhases
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! Separating total label tuples by multiplicative characters.
Dedekind independence does not require a generic integer direction. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.Channel.Filtration.Local
open Finset
open scoped Classical
variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    {p : I → D → D} {f : Data ℂ I D}

abbrev Directions (V : I → Submodule ℝ (D → ℝ)) := ∀ i, V i

def weightExp {V : I → Submodule ℝ (D → ℝ)} (w : Directions V) (t : I → D) :=
  Real.exp (∑ i, (w i).val (t i))

def character (V : I → Submodule ℝ (D → ℝ)) (t : I → D) :
    Multiplicative (Directions V) →* ℂ where
  toFun w := weightExp w.toAdd t
  map_one' := by simp [weightExp]
  map_mul' x y := by
    change (weightExp (V := V) (x.toAdd + y.toAdd) t : ℂ) = _
    simp only [weightExp,Pi.add_apply,Submodule.coe_add,
      sum_add_distrib,Real.exp_add,Complex.ofReal_mul]

variable {V : I → Submodule ℝ (D → ℝ)}
def Distinct (V : I → Submodule ℝ (D → ℝ)) :=
  ∀ i x y, (∀ z ∈ V i, z x = z y) → x = y

omit [Fintype D] [DecidableEq D] in
theorem Distinct.injective (h : Distinct V) : Function.Injective (character V) := by
  intro a b he
  funext i
  apply h i
  intro z hz
  let w := (Pi.single i ⟨z,hz⟩ : Directions V)
  have et (t : I → D) : character V t (Multiplicative.ofAdd w) = Real.exp (z (t i)) := by
    change (Real.exp (∑ j, (w j).val (t j)) : ℂ) = _
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [w]
    intro j _ hj
    simp [w,hj]
  exact Real.exp_injective (Complex.ofReal_injective
    ((et a).symm.trans ((DFunLike.congr_fun he _).trans (et b))))

omit [DecidableEq D] in
theorem Distinct.compare (h : Distinct V) (A : (I → D) → ℂ)
    (hs : ∀ w : Directions V, ∑ t, (weightExp w t : ℂ) * A t = 0) (t : I → D) : A t = 0 := by
  have hl := (linearIndependent_monoidHom (Multiplicative (Directions V)) ℂ).comp
    (character V) h.injective
  apply (Fintype.linearIndependent_iff.mp hl) A _ t
  funext w
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,Pi.zero_apply]
  refine Eq.trans (sum_congr rfl fun t _ => ?_) (hs w.toAdd)
  exact mul_comm _ _

end Holant.Channel.Filtration.Local
