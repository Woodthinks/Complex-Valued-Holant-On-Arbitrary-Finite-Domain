import Holant.CookClosest
import Holant.CookTask

/-! Three product identities force the palette and the exact number of
occurrences of the second anchor. All equalities hold for real weights,
including matrices with zero off-diagonal entries. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Cook.PairModel

variable {I : Type} {W : Matrix I I ℝ} {a b : I} (t : Task)

def front (i : Fin t.n) : Bool := decide (i.val < t.m)

theorem front_size : weight (front t) = t.m := by
  let e : {i // front t i = true} ≃ Fin t.m :=
    { toFun := fun i => ⟨i.val.val,of_decide_eq_true i.property⟩
      invFun := fun j => ⟨⟨j.val,j.isLt.trans t.small⟩,decide_eq_true j.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← weight_card,Fintype.card_congr e,Fintype.card_fin]

def lift {n : ℕ} (a b : I) (σ : Fin n → Bool) (i : Fin n) := if σ i then b else a

def target (x y : ℝ) := x^(t.n-t.m) * y^t.m

structure Locked (W : Matrix I I ℝ) (a b : I) (f : Fin t.n → I) : Prop where
  diag : (∏ i, W (f i) (f i)) = target t (W a a) (W b b)
  left : (∏ i, W (f i) a) = target t (W a a) (W a b)
  right : (∏ i, W (f i) b) = target t (W a b) (W b b)

theorem product_lift (a b : I) (f : I → ℝ) (σ : Fin t.n → Bool) (hs : weight σ = t.m) :
    (∏ i, f (lift a b σ i)) = target t (f a) (f b) := by
  simp only [weight,Finset.sum_boole,Nat.cast_id] at hs
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => σ i = true)
  rw [hs,Finset.card_univ,Fintype.card_fin] at e
  have hn : (Finset.univ.filter (fun i => ¬ σ i = true)).card = t.n-t.m := by omega
  simp only [lift,apply_ite f,Finset.prod_ite,Finset.prod_const,hn,hs,target]
  rw [mul_comm]

theorem product_ratio (W : Matrix I I ℝ) (f : Fin t.n → I) (a : I) :
    (∏ i, ratio W (f i) a) =
      (∏ i, W (f i) a)^2 / ((∏ i, W (f i) (f i)) * W a a ^ t.n) := by
  simp only [ratio,Finset.prod_div_distrib,Finset.prod_mul_distrib,Finset.prod_pow,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem Locked.ratios {t : Task} {f g : Fin t.n → I} (hf : Locked t W a b f)
    (hg : Locked t W a b g) :
    (∏ i, ratio W (f i) a) = (∏ i, ratio W (g i) a) ∧
    (∏ i, ratio W (f i) b) = (∏ i, ratio W (g i) b) := by
  simp only [product_ratio,hf.left,hf.right,hf.diag,hg.left,hg.right,hg.diag,and_self]

namespace Best
variable (h : Best W a b)
include h

theorem lock (σ : Fin t.n → Bool) (hs : weight σ = t.m) :
    Locked t W a b (lift a b σ) := by
  refine ⟨product_lift _ _ _ (fun x => W x x) σ hs,?_,product_lift _ _ _ (fun x => W x b) σ hs⟩
  rw [h.symmetric a b]
  exact product_lift _ _ _ (fun x => W x a) σ hs

theorem mix (σ : Fin t.n → Bool) :
    (∏ i, ratio W (lift a b σ i) a * ratio W (lift a b σ i) b) =
      ∏ _ : Fin t.n, ratio W a b := by
  apply Finset.prod_congr rfl
  intro i _
  unfold lift
  split
  · rw [h.diagonal,mul_one,h.flip]
  · rw [h.diagonal,one_mul]

theorem amount (σ : Fin t.n → Bool) :
    (∏ i, ratio W (lift a b σ i) a) = (ratio W a b)^(weight σ) := by
  rw [weight,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  unfold lift
  split
  · rw [h.flip,pow_one]
  · rw [h.diagonal,pow_zero]

theorem force {f : Fin t.n → I} (hf : Locked t W a b f) :
    ∃ σ, lift a b σ = f ∧ weight σ = t.m := by
  classical
  have g := h.lock t (front t) (front_size t)
  obtain ⟨u,v⟩ := hf.ratios g
  have eq : (∏ i, ratio W (f i) a * ratio W (f i) b) = ∏ _ : Fin t.n, ratio W a b := by
    rw [Finset.prod_mul_distrib,u,v,← Finset.prod_mul_distrib]
    exact h.mix t _
  have point := attainment (fun i => mul_nonneg (h.nonnegative _ _) (h.nonnegative _ _))
    (fun _ => h.pos) (fun i => h.maximum (f i)) eq
  let σ := fun i => decide (f i = b)
  have e : lift a b σ = f := by
    funext i
    rcases h.equality (f i) (point i) with r | r
    · simp [lift,σ,r,h.dist]
    · simp [lift,σ,r]
  refine ⟨σ,e,?_⟩
  rw [← e,h.amount,h.amount,front_size] at u
  exact (pow_right_strictAnti₀ h.pos h.lt).injective u

end Best
end Holant.Cook.PairModel
