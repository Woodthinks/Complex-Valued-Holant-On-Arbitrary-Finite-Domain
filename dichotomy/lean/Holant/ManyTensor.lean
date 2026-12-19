import Holant.ManyExpansion
import Holant.ManyLocal

/-! Coordinate identity between the product operator and the local incidence tables. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Many
open Matrix Invariant
namespace Local
variable {W C D : Type} {I : W → Type} (pin : (Σ v, I v) ≃ C × Bool)

abbrev Assignment (I : W → Type) (D : Type) := ∀ v, I v → D

def layout : Entry C D ≃ Assignment I D where
  toFun p v i := let e := pin ⟨v,i⟩; if e.2 then p.2 e.1 else p.1 e.1
  invFun x := (fun c => x (pin.symm (c,false)).1 (pin.symm (c,false)).2,
               fun c => x (pin.symm (c,true)).1 (pin.symm (c,true)).2)
  left_inv p := by
    refine Prod.ext (funext fun c => ?_) (funext fun c => ?_) <;>
      simp only [Sigma.eta,Equiv.apply_symm_apply,Bool.false_eq_true,ite_false,ite_true]
  right_inv x := by
    funext v i
    have h (a : C × Bool) :
        (if a.2 then x (pin.symm (a.1,true)).1 (pin.symm (a.1,true)).2
          else x (pin.symm (a.1,false)).1 (pin.symm (a.1,false)).2) =
          x (pin.symm a).1 (pin.symm a).2 := by
      rcases a with ⟨_,_|_⟩ <;> rfl
    exact (h (pin ⟨v,i⟩)).trans (congrArg (fun z : Σ v, I v => x z.1 z.2)
      (pin.symm_apply_apply ⟨v,i⟩))

def unpack (T : Op C D) (x : Assignment I D) :=
  T ((layout pin).symm x).1 ((layout pin).symm x).2

theorem unpack_cont : Continuous (unpack (D := D) pin) :=
  continuous_pi fun _ => continuous_id'.matrix_elem _ _

variable [Fintype W] [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def tensor (f : ∀ v, (I v → D) → ℂ) : Op C D :=
  Matrix.of fun x y => ∏ v, f v (layout pin (x,y) v)

omit [DecidableEq W] [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] in
theorem unpack_tensor (f : ∀ v, (I v → D) → ℂ) (x : Assignment I D) :
    unpack pin (tensor pin f) x = ∏ v, f v (x v) := by
  simp only [unpack,tensor,of_apply,Prod.mk.eta,Equiv.apply_symm_apply]

omit [DecidableEq W] [∀ v, DecidableEq (I v)] [DecidableEq C] in
theorem kernel (g : Group C D) (x y : Entry C D) :
    (∏ v, ∏ i : I v, let a := pin ⟨v,i⟩; if a.2 then (g a.1).inv (layout pin y v i) (layout pin x v i)
                       else (g a.1).val (layout pin x v i) (layout pin y v i)) =
      stack (fun c => (g c).val) x.1 y.1 * stack (fun c => (g c).inv) y.2 x.2 := by
  let w := fun a : C × Bool =>
    if a.2 then (g a.1).inv (y.2 a.1) (x.2 a.1) else (g a.1).val (x.1 a.1) (y.1 a.1)
  have e : (∏ a, w a) =
      stack (fun c => (g c).val) x.1 y.1 * stack (fun c => (g c).inv) y.2 x.2 := by
    simp only [Fintype.prod_prod_type,Fintype.prod_bool,w,ite_true,Bool.false_eq_true,
      ite_false,stack,of_apply,Finset.prod_mul_distrib,mul_comm]
  rw [← e,← pin.prod_comp,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => ?_
  simp only [layout,Equiv.coe_fn_mk,w]
  split <;> rfl

theorem tensor_act (g : Group C D) (f : ∀ v, (I v → D) → ℂ) :
    tensor pin (act pin g f) = Many.act g (tensor pin f) := by
  ext x y
  change (∏ v, act pin g f v (layout pin (x,y) v)) = _
  unfold act
  rw [Fintype.prod_sum,← (layout pin).sum_comp,Fintype.sum_prod_type]
  simp only [Many.act,Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib,kernel]
  change (total g).val x w * (total g).inv z y * tensor pin f w z = _
  rw [mul_right_comm]

end Local
end Holant.Many
