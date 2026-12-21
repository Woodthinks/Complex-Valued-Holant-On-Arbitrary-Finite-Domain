import Framework.Switch
import Holant.Structure

/-! Two-copy switching without complex conjugation. Every compatible
mask for local independent factors gives a split of the boundary. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
namespace Holant.Framework.Switching
open BinaryCode Structure
variable {A D V E B I : Type} {r : I → ℕ}

def swap (w : A → K) (x y : A → D) : A → D :=
  fun i => if w i=1 then x i else y i

def Accepts (f : (A → D) → ℂ) (w : A → K) :=
  ∀ x y, f x*f y = f (swap w x y)*f (swap w y x)

def exchange (D : Type) (w : A → K) : Equiv.Perm ((A → D) × (A → D)) where
  toFun t := (swap w t.1 t.2,swap w t.2 t.1)
  invFun t := (swap w t.1 t.2,swap w t.2 t.1)
  left_inv t := Prod.ext (by funext i; by_cases k : w i=1 <;> simp [swap,k])
    (by funext i; by_cases k : w i=1 <;> simp [swap,k])
  right_inv t := Prod.ext (by funext i; by_cases k : w i=1 <;> simp [swap,k])
    (by funext i; by_cases k : w i=1 <;> simp [swap,k])

variable (G : Wiring r V E B) (u : E → K) (w : B → K)

theorem port_swap (a b : E → D) (x y : B → D) (v : V) :
    G.port (swap u a b) (swap w x y) v =
      swap (G.port u w v) (G.port a x v) (G.port b y v) := by
  funext i
  have e (p : (E × Bool) ⊕ B) :
      Sum.elim (fun q => swap u a b q.1) (swap w x y) p =
        if Sum.elim (fun q => u q.1) w p=1 then Sum.elim (fun q => a q.1) x p
        else Sum.elim (fun q => b q.1) y p := by cases p <;> rfl
  exact e (G.pin ⟨v,i⟩)

theorem global [Fintype V] [Fintype E] [DecidableEq E] [Fintype D]
    (f : (i : I) → (Fin (r i) → D) → ℂ)
    (m : ∀ v, Accepts (f (G.label v)) (G.port u w v)) : Accepts (G.eval f) w := by
  intro x y
  unfold Wiring.eval
  rw [Finset.sum_mul,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (exchange D u) _ _ (fun t => ?_)
  unfold Wiring.term
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [exchange,Equiv.coe_fn_mk,port_swap]
  exact m v _ _

theorem splits {n : ℕ} {f : Tensor D n} {m : Fin n → K} (p : Accepts f m) :
    Splits f (Finset.univ.filter (fun i => m i=1)) := by
  apply (splits_iff_minors _ _).mpr
  intro x y
  have h (z t : Fin n → D) :
      mix (Finset.univ.filter (fun i => m i=1)) z t = swap m z t := by
    funext j
    simp only [swap,mix,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [h,h]
  exact p x y

end Holant.Framework.Switching
