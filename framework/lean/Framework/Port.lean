import Framework.States
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! The states visible at both ends of a linear observation. The common
quotient is dual to the intersection of the two dual images. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
namespace Holant.Framework.PortQuotient
open Module LinearMap

variable {K D U W : Type} [Field K] [AddCommGroup D] [Module K D]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]

def fibre (P : D →ₗ[K] U) {u : U} (x : D) (hx : P x = u) :
    P.ker ≃ {d // P d = u} where
  toFun a := ⟨a.val+x,by rw [map_add,mem_ker.mp a.property,hx,zero_add]⟩
  invFun a := ⟨a.val-x,by rw [mem_ker,map_sub,a.property,hx,sub_self]⟩
  left_inv a := Subtype.ext (add_sub_cancel_right _ _)
  right_inv a := Subtype.ext (sub_add_cancel _ _)

variable (P : D →ₗ[K] U) (Q : D →ₗ[K] W)

abbrev joint := P.ker ⊔ Q.ker
abbrev Common := D ⧸ joint P Q
abbrev H := P.dualMap.range ⊓ Q.dualMap.range

def first (hp : Function.Surjective P) (u : U) : Common P Q :=
  (joint P Q).mkQ (Function.surjInv hp u)

def second (hq : Function.Surjective Q) (w : W) : Common P Q :=
  (joint P Q).mkQ (Function.surjInv hq w)

theorem first_apply (hp : Function.Surjective P) (x : D) :
    first P Q hp (P x) = (joint P Q).mkQ x := by
  apply (Submodule.Quotient.eq (joint P Q)).mpr
  exact (le_sup_left : P.ker ≤ joint P Q) (by rw [mem_ker,map_sub,
    Function.surjInv_eq hp,sub_self])

theorem second_apply (hq : Function.Surjective Q) (x : D) :
    second P Q hq (Q x) = (joint P Q).mkQ x := by
  apply (Submodule.Quotient.eq (joint P Q)).mpr
  exact (le_sup_right : Q.ker ≤ joint P Q) (by rw [mem_ker,map_sub,
    Function.surjInv_eq hq,sub_self])

theorem compatible (hp : Function.Surjective P) (hq : Function.Surjective Q) (u : U) (w : W) :
    (∃ x, P x=u ∧ Q x=w) ↔ first P Q hp u = second P Q hq w := by
  constructor
  · rintro ⟨x,rfl,rfl⟩
    rw [first_apply,second_apply]
  · intro eq
    have m := (Submodule.Quotient.eq (joint P Q)).mp eq
    obtain ⟨a,ha,b,hb,h⟩ := Submodule.mem_sup.mp m
    refine ⟨Function.surjInv hp u - a,?_,?_⟩
    · rw [map_sub,mem_ker.mp ha,Function.surjInv_eq hp,sub_zero]
    · have e : Function.surjInv hp u - a = b + Function.surjInv hq w := by
        rw [sub_eq_iff_eq_add]
        calc _ = (Function.surjInv hp u - Function.surjInv hq w) + Function.surjInv hq w :=
                       (sub_add_cancel _ _).symm
             _ = _ := by rw [← h]; abel
      rw [e,map_add,mem_ker.mp hb,Function.surjInv_eq hq,zero_add]

variable [FiniteDimensional K D]

theorem common_dimension : finrank K (Common P Q) = finrank K (H P Q) := by
  unfold H
  rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.range_dualMap_eq_dualAnnihilator_ker,← Submodule.dualAnnihilator_sup_eq]
  exact Nat.add_left_cancel ((Nat.add_comm _ _).trans
    ((joint P Q).finrank_quotient_add_finrank.trans
      (Subspace.finrank_add_finrank_dualAnnihilator_eq (joint P Q)).symm))

theorem dimension_formula (hp : Function.Surjective P) (hq : Function.Surjective Q) :
    finrank K (P.prod Q).ker + finrank K U + finrank K W =
      finrank K D + finrank K (H P Q) := by
  have a := P.finrank_range_add_finrank_ker
  have b := Q.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hp,finrank_top] at a
  rw [LinearMap.range_eq_top.mpr hq,finrank_top] at b
  have h := Submodule.finrank_sup_add_finrank_inf_eq P.ker Q.ker
  have e := (joint P Q).finrank_quotient_add_finrank
  rw [← common_dimension,ker_prod]
  unfold Common joint at *
  omega

variable [Fintype K] [Fintype D]

omit [FiniteDimensional K D] in
theorem count_on (hp : Function.Surjective P) (hq : Function.Surjective Q) (u : U) (w : W)
    (e : first P Q hp u = second P Q hq w) :
    Nat.card {d // P d=u ∧ Q d=w} = Fintype.card K ^ finrank K (P.prod Q).ker := by
  classical
  obtain ⟨x,hx,hx'⟩ := (compatible P Q hp hq u w).mpr e
  let eq : {d // P d=u ∧ Q d=w} ≃ {d // (P.prod Q) d=(u,w)} :=
    Equiv.subtypeEquiv (Equiv.refl D) (by intro d; simp)
  rw [Nat.card_congr eq,← Nat.card_congr (fibre (P.prod Q) (u := (u,w)) x (Prod.ext hx hx')),
    Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := K)]

theorem count (hp : Function.Surjective P) (hq : Function.Surjective Q) (u : U) (w : W)
    [DecidableEq (Common P Q)] :
    Nat.card {d // P d=u ∧ Q d=w} =
      if first P Q hp u = second P Q hq w then
        Fintype.card K ^ (finrank K D + finrank K (H P Q) - (finrank K U + finrank K W))
      else 0 := by
  split
  · rename_i he
    rw [count_on P Q hp hq u w he,← dimension_formula P Q hp hq,add_assoc,Nat.add_sub_cancel]
  · rename_i he
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun d => he
      ((compatible P Q hp hq u w).mp ⟨d.val,d.property⟩)⟩)

end Holant.Framework.PortQuotient
