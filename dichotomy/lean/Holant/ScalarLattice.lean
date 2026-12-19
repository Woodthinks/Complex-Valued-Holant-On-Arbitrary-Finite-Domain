import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis

/-! Integral relations tested by the covers. Splitting the image once
gives one relation for each column, in every coefficient group. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical
variable {X Y A : Type} [Fintype X] [Fintype Y] [AddCommGroup A]

def letter (x : X) : X → ℤ := Pi.single x 1

def pairing (f : X → A) : (X → ℤ) →+ A where
  toFun n := ∑ i, n i • f i
  map_zero' := by simp
  map_add' n m := by simp [add_smul,sum_add_distrib]

theorem pairing_letter (f : X → A) (x : X) : pairing f (letter x) = f x := by
  simp [pairing,letter,Pi.single_apply,ite_smul]

theorem pairing_hom (f : (X → ℤ) →+ A) (n : X → ℤ) :
    f n = pairing (fun x => f (letter x)) n := by
  change _ = ∑ x, n x • f (letter x)
  simp only [← map_zsmul,← map_sum]
  congr 1
  exact (univ_sum_single n).symm.trans (sum_congr rfl fun i _ => by
    rw [letter,← Pi.single_smul,zsmul_eq_mul,mul_one,Int.cast_id])

abbrev Incidence (X Y : Type) := (X → ℤ) →ₗ[ℤ] (Y → ℤ)

namespace Incidence

variable (M : Incidence X Y)

omit [Fintype Y] in
theorem splits : ∃ g, M.rangeRestrict ∘ₗ g = LinearMap.id :=
  LinearMap.exists_rightInverse_of_surjective M.rangeRestrict M.range_rangeRestrict

def sectionMap : LinearMap.range M →ₗ[ℤ] (X → ℤ) := (splits M).choose

def relation (x : X) : X → ℤ := letter x - sectionMap M (M.rangeRestrict (letter x))

omit [Fintype Y] in
theorem exact (x : X) : M (relation M x) = 0 := by
  rw [relation,map_sub]
  exact sub_eq_zero.mpr (congrArg Subtype.val (LinearMap.congr_fun
    (splits M).choose_spec (M.rangeRestrict (letter x)))).symm

theorem decompose [DivisibleBy A ℤ] (f : X → A) :
    ∃ w : Y → A, ∀ x, f x = pairing f (relation M x) + pairing w (M (letter x)) := by
  let L := (pairing f).comp (sectionMap M).toAddMonoidHom
  obtain ⟨F,hF⟩ := (Module.Baer.of_divisible A).extension_property_addMonoidHom
    M.range.subtype.toAddMonoidHom (fun _ _ e => Subtype.ext e) L
  refine ⟨fun y => F (letter y),fun x => ?_⟩
  have he : F (M (letter x)) = pairing f (sectionMap M (M.rangeRestrict (letter x))) :=
    DFunLike.congr_fun hF (M.rangeRestrict (letter x))
  rw [← pairing_hom,he,relation,map_sub,pairing_letter,sub_add_cancel]

end Incidence
end Holant.PhaseFlow
