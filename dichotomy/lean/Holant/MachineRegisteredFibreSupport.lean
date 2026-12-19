import Holant.MachineTypedFibre

/-! The numerical anchoring of a fibre preserves the support of the
registered contraction, accounting for every local anchor scalar. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Quadratic.Mixed.WeylNetwork.Fibre
open Channel.Filtration.Rigid
open scoped Classical
attribute [local instance] portFinite

variable {K L : Type} [Field K] [Field L] (B : Fibre K) (φ : K →+* L) (z : B.Marks)

theorem load_support (f : ∀ v, State B.reg.p B.reg.D v → L)
    (P : ∀ v, Pieces.Matrices L (B.A v) (B.H v))
    (factor : ∀ v, Pieces.Factor φ (B.data v) (f v) (P v)) (live : B.valid z) :
    (B.load z).value ≠ 0 ↔ eval B.reg.p f ≠ 0 := by
  choose c hc he using fun v => ((factor v).anchor (live v)).2.1
  let w := ∏ v, c v
  have hw : w ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun v _ => hc v)
  have hvalue : φ (B.load z).value = w * eval B.reg.p f := by
    change φ (∑ x : ∀ e, B.reg.D e, ∏ v, Pieces.main (B.data v) (z v) (read B.reg.p x v)) =
      w * ∑ x : ∀ e, B.reg.D e, ∏ v, f v (read B.reg.p x v)
    rw [map_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_prod,show (∏ v,φ (Pieces.main (B.data v) (z v) (read B.reg.p x v))) =
      ∏ v, c v * f v (read B.reg.p x v) from
        Finset.prod_congr rfl (fun v _ => congrFun (he v) (read B.reg.p x v)),Finset.prod_mul_distrib]
  rw [← map_ne_zero_iff φ φ.injective,hvalue,mul_ne_zero_iff]
  exact ⟨And.right,fun h => ⟨hw,h⟩⟩

end Holant.Quadratic.Mixed.WeylNetwork.Fibre

namespace Holant.Quadratic.Mixed.WeylNetwork.TypedFibre
open scoped Classical

variable {K : Type} [Field K] (T : TypedFibre K)

theorem registered_eval (f : ∀ v, (∀ i : T.retained v, T.A (T.p ⟨v,i⟩).1) → K) :
    eval T.source.p (fun v a => f (T.site.symm v) (T.regWord v a)) =
      ∑ x : ∀ e, T.A e, ∏ v, f v (fun i => x (T.p ⟨v,i⟩).1) := by
  let words := Equiv.piCongrLeft T.A T.regWire.symm
  unfold eval
  refine Fintype.sum_equiv words _ _ fun x => ?_
  refine Fintype.prod_equiv T.site.symm _ _ fun v => ?_
  have transport {I : Type} (D : I → Type) (q : ∀ i, D i) {a b : I} (e : a = b) :
      cast (congrArg D e) (q a) = q b := by subst b; rfl
  apply congrArg (f (T.site.symm v))
  funext i
  have h (e : Fin (Fintype.card T.R)) : words x (T.regWire.symm e) = x e :=
    Equiv.piCongrLeft_apply_apply _ _ _ _
  change cast (congrArg T.A (T.reg_index v i)) (x (T.regEnds ⟨v,T.regPort v i⟩).1) = _
  rw [← h]
  exact transport T.A (words x) (T.reg_index v i)

end Holant.Quadratic.Mixed.WeylNetwork.TypedFibre
