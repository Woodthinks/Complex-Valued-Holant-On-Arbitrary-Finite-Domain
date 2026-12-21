import Framework.Transfer
import Holant.Structure

/-! Rectangular changes of coordinates chosen independently at every end of every edge. The two ends of a loop can have different maps. -/
set_option autoImplicit false
set_option maxHeartbeats 1120000
noncomputable section
namespace Holant.Framework.Incidence
open Matrix Bond Structure

variable {I V E D L : Type} {r : I → ℕ} (G : Wiring r V E Empty)
variable [Fintype V] [Fintype E] [DecidableEq E] [Fintype D] [Fintype L]
variable (f : (i : I) → Tensor D (r i))

def indexed : Wiring (r ∘ G.label) V E Empty where
  label := id
  pin := G.pin

def localize {n : ℕ} (a : Tensor D n) (U : Fin n → Matrix D L ℂ) : Tensor L n :=
  fun x => ∑ w, a w * ∏ j, U j (w j) (x j)

def labels (U : E × Bool → Matrix D L ℂ) (v : V) :=
  localize (f (G.label v)) (fun j => U (ports G ⟨v,j⟩))

omit [Fintype L] in
theorem expanded (U : E × Bool → Matrix D L ℂ) (y : E → L) :
    (∑ w : E × Bool → D, weight G f w * ∏ p, U p (w p) (y p.1)) =
      (indexed G).term (labels G f U) y Empty.elim := by
  classical
  let a : (E × Bool → D) ≃ ((v : V) → Fin (r (G.label v)) → D) :=
    ((ports G).symm.arrowCongr (Equiv.refl D)).trans
      (Equiv.piCurry fun (v : V) (_ : Fin (r (G.label v))) => D)
  unfold Wiring.term labels localize
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv a
  intro w
  rw [← (ports G).prod_comp (fun p => U p (w p) (y p.1)), Fintype.prod_sigma]
  unfold weight
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  change f (G.label v) (a w v) * _ = f (G.label v) (a w v) * _
  apply congrArg (f (G.label v) (a w v) * ·)
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← endpoint G y v j]
  rfl

theorem exchange (U : E × Bool → Matrix D L ℂ) :
    (indexed G).eval (labels G f U) Empty.elim =
      value (weight G f) (fun e => U (e,false)*(U (e,true))ᵀ) := by
  unfold Wiring.eval
  simp_rw [← expanded]
  unfold value
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Matrix.mul_apply,Fintype.prod_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.prod_prod_type]
  congr 1
  exact Finset.prod_congr rfl fun e _ => by rw [Fintype.prod_bool,mul_comm];rfl

end Holant.Framework.Incidence
