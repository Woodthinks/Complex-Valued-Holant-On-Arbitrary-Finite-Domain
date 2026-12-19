import Holant.ChannelFlagAmalgam
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A place relating two parametrizations

If every relation in one parametrization vanishes at a second point,
a prime under the kernel of the point gives a generic field. A valuation
ring dominating the localization transports all coordinates to a common
residue extension. The argument makes no assumption that the orbit is
already closed.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Extension


open IsLocalRing

variable {A B E k : Type} [CommRing A] [CommRing B] [Field E] [Field k]

theorem generic (f : A →+* B) (y : A →+* k) (h : RingHom.ker f ≤ RingHom.ker y) :
    ∃ (L : Type) (_ : Field L) (i : B →+* L), RingHom.ker (i.comp f) ≤ RingHom.ker y := by
  have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
  obtain ⟨p,hp,hpy⟩ := Ideal.exists_minimalPrimes_le h
  obtain ⟨q,hq,_,e⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes (I := ⊥) f p hp
  let L := FractionRing (B ⧸ q)
  let j := algebraMap (B ⧸ q) L
  have hj : Function.Injective j := IsFractionRing.injective _ _
  refine ⟨L,inferInstance,j.comp (Ideal.Quotient.mk q),fun a ha => hpy ?_⟩
  rw [← e,Ideal.mem_comap,← Ideal.Quotient.eq_zero_iff_mem]
  exact hj ((RingHom.mem_ker.mp ha).trans (map_zero j).symm)

theorem dominate (f : A →+* E) (y : A →+* k) (h : RingHom.ker f ≤ RingHom.ker y) :
    ∃ (V : ValuationSubring E) (u : A →+* V),
      (∀ a, V.subtype (u a) = f a) ∧ RingHom.ker ((residue V).comp u) = RingHom.ker y := by
  let p := RingHom.ker y
  have : p.IsPrime := RingHom.ker_isPrime y
  let P := Localization.AtPrime p
  have hg : ∀ z : p.primeCompl, IsUnit (f z) :=
    fun z => isUnit_iff_ne_zero.mpr fun hz => z.property (h (RingHom.mem_ker.mpr hz))
  let g : P →+* E := IsLocalization.lift hg
  obtain ⟨V,hV,ht⟩ := IsLocalRing.exists_factor_valuationRing g
  let t := g.codRestrict V.toSubring hV
  let u : A →+* V := t.comp (algebraMap A P)
  refine ⟨V,u,fun a => IsLocalization.lift_eq hg a,?_⟩
  ext a
  rw [RingHom.mem_ker,RingHom.comp_apply,residue_eq_zero_iff]
  change t (algebraMap A P a) ∈ maximalIdeal V ↔ a ∈ p
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff P p a]
  exact not_iff_not.mpr (isUnit_map_iff t _)

theorem place (f : A →+* B) (y : A →+* k) (h : RingHom.ker f ≤ RingHom.ker y) :
    ∃ (L : Type) (_ : Field L) (i : B →+* L) (V : ValuationSubring L) (u : A →+* V)
      (F : Type) (_ : Field F) (_ : IsAlgClosed F) (j : k →+* F) (φ : V →+* F),
      (∀ a, V.subtype (u a) = i (f a)) ∧ (∀ a, φ (u a) = j (y a)) ∧
      ∀ a ∈ maximalIdeal V, φ a = 0 := by
  obtain ⟨L,s,i,hi⟩ := generic f y h
  obtain ⟨V,u,hu,he⟩ := dominate _ _ hi
  obtain ⟨R,t,r,b,hb⟩ := coincidence _ _ he
  let F := AlgebraicClosure R
  let q := algebraMap R F
  refine ⟨L,s,i,V,u,F,inferInstance,inferInstance,q.comp b,q.comp (r.comp (residue V)),
    hu,fun a => congrArg q (hb a),fun a ha => ?_⟩
  rw [RingHom.comp_apply,RingHom.comp_apply,(residue_eq_zero_iff _).mpr ha,map_zero,map_zero]


end Extension

end Holant.Channel.Filtration