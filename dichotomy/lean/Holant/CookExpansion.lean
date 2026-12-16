import Holant.CookPorts
import Holant.CookTwoWire

/-! Expansion of a directed gate array into a sum over sector choices.
Identity gates contribute weight one in every pair of sectors. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.TwoWire
open Channel Channel.Mixing
open scoped Classical Kronecker

variable {I D : Type} [Fintype I] [Fintype D] [DecidableEq D]
variable {P : I → Op D} {W : Matrix I I ℝ}

def coefficient (W : Matrix I I ℝ) (b : Bool) (i j : I) : ℂ :=
  if b then (W i j : ℂ) else 1

theorem expand_gate (h : Sector.Family P W) (b : Bool) (x y u v : D) :
    withId (graphArray P W) b (x,y) (u,v) =
    ∑ p : I × I, coefficient W b p.1 p.2 * (P p.1 x u * P p.2 y v) := by
  rw [Fintype.sum_prod_type]
  cases b
  · simp only [withId,coefficient,Bool.false_eq_true,ite_false,one_mul]
    have xx : (∑ i, P i x u) = (1 : Op D) x u := by rw [← Matrix.sum_apply,h.total]
    have yy : (∑ i, P i y v) = (1 : Op D) y v := by rw [← Matrix.sum_apply,h.total]
    simp only [← Finset.mul_sum,← Finset.sum_mul,xx,yy]
    rw [← Matrix.kronecker_apply,Matrix.one_kronecker_one]
  · simp only [withId,coefficient,ite_true,graphArray,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,Matrix.kronecker_apply]

def unpair (n : ℕ) (I : Type) : (Fin n → I × I) ≃ (Fin n × Bool → I) where
  toFun p s := if s.2 then (p s.1).2 else (p s.1).1
  invFun f i := (f (i,false),f (i,true))
  left_inv _ := rfl
  right_inv f := by
    funext s
    rcases s with ⟨i,_|_⟩ <;> rfl

variable (C : TwoWire Bool)

def product (W : Matrix I I ℝ) (p : Fin C.n × Bool → I) :=
  ∏ i, coefficient W (C.label i) (p (i,false)) (p (i,true))

theorem expansion (h : Sector.Family P W) :
    C.value (withId (graphArray P W)) =
      ∑ p, C.product W p * Sector.evaluate P C.wire p := by
  unfold value Sector.evaluate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin C.n × Bool → I)))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [expand_gate h]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (unpair C.n I) _ _ ?_
  intro p
  simp only [product,unpair,Equiv.coe_fn_mk,ite_true,Bool.false_eq_true,ite_false,
    Finset.prod_mul_distrib,Fintype.prod_prod_type,Fintype.prod_bool]
  ac_rfl

theorem interaction (h : Sector.Family P W) {V : Type} [Fintype V] [DecidableEq V]
    {n : ℕ} (f : Fin C.n × Bool ≃ V × Fin n) (z : V → Fin n)
    (e : ∀ i, f (C.wire i) = ((f i).1,finRotate n (f i).2)) :
    C.value (withId (graphArray P W)) =
      ∑ a : V → I, C.product W (fun j => a (f j).1) * ∏ v, (Sector.size (P (a v)) : ℂ) :=
  (C.expansion h).trans (Sector.weighted h C.wire f z e _)

end Holant.Cook.TwoWire
