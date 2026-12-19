import Holant.BouquetGaugeTransfer
import Holant.BouquetHull
import Holant.FiniteGadgetTests
import Holant.ZariskiRealGenericTransfer

/-! Algebraic rank strata transport the bouquet passing property under
field automorphisms. Together with its finite real presentation, this makes
the passing locus complex algebraic. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Directed
open Bouquet Interpolation
open Channel.Filtration

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]

omit [Nonempty D] in
private theorem act_map_eq_zero_iff (σ : ℂ ≃+* ℂ) (g : Physical.Group ℂ Bool D) (T : Four D) :
    Packed.act g (σ ∘ T) = 0 ↔ T = 0 := by
  constructor
  · intro h
    have he := congrArg (Packed.act g⁻¹) h
    rw [← Packed.act_mul,inv_mul_cancel,Packed.act_one,Packed.acts_zero] at he
    funext x
    exact σ.injective ((congrFun he x).trans (map_zero σ).symm)
  · rintro rfl
    have h : (σ ∘ (0 : Four D)) = 0 := funext fun _ => map_zero σ
    rw [h,Packed.acts_zero]

theorem passesBase_map (σ : ℂ ≃+* ℂ) (T : Four D) :
    PassesBase (σ ∘ T) ↔ PassesBase T := by
  rw [passesBase_iff_algebraicPass_at (Gauge.minimizer_balanced (σ ∘ T))
    (Gauge.closure_invariant (Gauge.minimizer_mem (σ ∘ T))),
    passesBase_iff_algebraicPass_at (Gauge.minimizer_balanced T)
    (Gauge.closure_invariant (Gauge.minimizer_mem T))]
  obtain ⟨g,hg⟩ := minimizer_map_orbit σ T
  rw [← hg,act_map_eq_zero_iff,algebraicPass_act,algebraicPass_map]

theorem passes_hull : hull {T : Four D | PassesBase T} = {T | PassesBase T} := by
  apply passes_hull_of_real_generics (fun σ T => (passesBase_map σ T).mpr)
  intro P hp hreal
  let : P.IsPrime := hp
  exact exists_real_generic_of_real_density (algebraMap ℚ ℂ) hreal
    (readPairTensor_regular false false)

/-- At a fixed alphabet format, a finite family recognizes all tables
in the format, with no algebraicity hypothesis on the table entries. -/
theorem finite_gadget_tests (F : Alphabet D) :
    ∃ S : Finset (Gadget F), ∀ x : FormatCoordinates F → ℂ,
      (∀ G ∈ S, PassesBase (formatGadgetValue F G x)) ↔
        ∀ G : Gadget F, PassesBase (formatGadgetValue F G x) :=
  finite_gadget_tests_of_bouquet_hull F passes_hull

theorem finite_passes_tests (F : Alphabet D) :
    ∃ S : Finset (Gadget F), Passes F ↔ ∀ G ∈ S, PassesBase G.eval :=
  finite_passes_tests_of_bouquet_hull F passes_hull

end Holant.Directed

namespace Holant.Many

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {F : Alphabet D}

theorem whole_of_directed (h : Directed.Passes F) : Whole F :=
  whole_of_directed_of_hull Directed.passes_hull h

end Holant.Many
