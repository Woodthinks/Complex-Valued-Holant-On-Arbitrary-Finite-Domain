import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Extending the residue of units

An algebraically closed residue overfield has divisible unit group.
Baer's criterion extends the residue homomorphism from local units
to all units of the fraction field. This removes unit factors from
the weight-zero coordinates without choosing a uniformizer.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Smith

variable {K k : Type} [Field K] [Field k] [IsAlgClosed k]

@[instance_reducible] def alg_divisible : DivisibleBy (Additive kˣ) ℤ := by
  let _ : DivisibleBy (Additive kˣ) ℕ := by
    refine divisibleByOfSMulRightSurj _ _ ?_
    intro n hn x
    obtain ⟨a,h⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : k) (Nat.pos_of_ne_zero hn)
    have ha : a ≠ 0 := fun e => x.toMul.ne_zero (by rw [← h,e,zero_pow hn])
    refine ⟨Additive.ofMul (Units.mk0 a ha),?_⟩
    change (Units.mk0 a ha) ^ n = x.toMul
    exact Units.ext (by simpa using h)
  exact AddGroup.divisibleByIntOfDivisibleByNat _

theorem extend_hom {G H : Type} [CommGroup G] [CommGroup H]
    (ι : G →* H) (hi : Function.Injective ι) (φ : G →* kˣ) :
    ∃ χ : H →* kˣ, ∀ u, χ (ι u) = φ u := by
  let _ := alg_divisible (k := k)
  obtain ⟨h,e⟩ := (Module.Baer.of_divisible (Additive kˣ)).extension_property_addMonoidHom
    ι.toAdditive (show Function.Injective ι.toAdditive from hi) φ.toAdditive
  refine ⟨MonoidHom.toAdditive.symm h,fun u => ?_⟩
  exact DFunLike.congr_fun e (Additive.ofMul u)

theorem lift_units (A : ValuationSubring K) (φ : A →+* k) :
    ∃ χ : Kˣ →* kˣ, ∀ u : Aˣ, χ (Units.map A.subtype.toMonoidHom u) =
      Units.map φ.toMonoidHom u := by
  refine extend_hom _ ?_ _
  intro x y h
  exact Units.ext (Subtype.ext (congrArg Units.val h))


end Smith

end Holant.Channel.Filtration