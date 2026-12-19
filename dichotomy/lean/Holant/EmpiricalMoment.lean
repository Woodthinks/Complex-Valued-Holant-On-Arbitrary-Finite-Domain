import Holant.WeightCompare

/-! The law with prescribed empirical moments is unique on the
occupied coordinates. Distinct names may have nontrivial multiplicities. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight.Empirical
open Finset
open scoped Classical
variable {D X Y : Type} [Fintype X] [Fintype Y]
  {U : Submodule ℝ (D → ℝ)} {a : X → D} {b : Y → D} {z w : D → ℝ}

def Fits (U : Submodule ℝ (D → ℝ)) (a : X → D) (b : Y → D) (z : D → ℝ) : Prop :=
  z ∈ U ∧ ∀ u ∈ U, ∑ x, Real.exp (z (a x)) * u (a x) =
    ∑ y, ((Fintype.card Y : ℝ)⁻¹) * u (b y)

theorem Fits.agree (hz : Fits U a b z) (hw : Fits U a b w) (i : X) :
    Real.exp (z (a i)) = Real.exp (w (a i)) := by
  let p := fun x => Real.exp (z (a x))
  let q := fun x => Real.exp (w (a x))
  have hp : p = q := by
    apply log_compare (u := fun _ => p) (v := fun _ => q)
      (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds)
      (fun _ _ _ => ⟨Real.exp_pos _,Real.exp_pos _⟩)
    intro n
    have hu := U.sub_mem hz.1 hw.1
    simp only [p,q,Real.log_exp,sub_mul,sum_sub_distrib]
    exact sub_eq_zero.mpr ((hz.2 _ hu).trans (hw.2 _ hu).symm)
  exact congrFun hp i

theorem Fits.reindex {J K : Type} [Fintype J] [Fintype K]
    (h : Fits U a b z) (e : J ≃ X) (f : K ≃ Y) : Fits U (a ∘ e) (b ∘ f) z := by
  refine ⟨h.1,fun u hu => ?_⟩
  rw [Fintype.card_congr f]
  exact (e.sum_comp (fun x => Real.exp (z (a x)) * u (a x))).trans <|
    (h.2 u hu).trans (f.sum_comp fun y => ((Fintype.card Y : ℝ)⁻¹) * u (b y)).symm

end Holant.Weight.Empirical
