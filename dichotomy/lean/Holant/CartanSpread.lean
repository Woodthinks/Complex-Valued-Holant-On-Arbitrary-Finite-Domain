import Holant.CartanFlow

/-! The sum of all the pushes at a vertex is a reversal modulo central
directions. Different partners contribute commuting images. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan
open LinearMap Module
open scoped Classical
variable {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]
  {B : ∀ i, Brackets (A i)} {Q : ∀ i, Form (A i)}

namespace Flow
variable (R : Flow B Q) [Fintype I]

def spread : (∀ i, A i) →ₗ[ℝ] (∀ i, A i) where
  toFun x i := ∑ j, R.F i j (x j)
  map_add' := by intros; funext i; simp [Finset.sum_add_distrib]
  map_smul' := by intros; funext i; simp [Finset.smul_sum]

theorem spread_symm (x y : ∀ i, A i) :
    (productForm Q).inner (R.spread x) y = (productForm Q).inner x (R.spread y) := by
  change (∑ i, (Q i).inner (∑ j, R.F i j (x j)) (y i)) =
    ∑ i, (Q i).inner (x i) (∑ j, R.F i j (y j))
  simp only [Form.sum,Form.sum_right,R.adj]
  rw [Finset.sum_comm]

theorem spread_against (x : ∀ i, A i) (i j : I) (z : A j) :
    (B i).op (R.spread x i) (R.F i j z) =
      (B i).op (R.F i j (x j)) (R.F i j z) := by
  change (B i).op (∑ k, R.F i k (x k)) _ = _
  rw [map_sum,LinearMap.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  exact fun k _ hk => R.separate _ _ _ hk _ _

theorem spread_anti (x y : ∀ i, A i) :
    R.spread ((product B).op x y) = (product B).op (R.spread y) (R.spread x) := by
  funext i
  change (∑ j, R.F i j ((B j).op (x j) (y j))) =
    (B i).op (R.spread y i) (∑ j, R.F i j (x j))
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (R.anti i j _ _).trans (R.spread_against y i j _).symm

theorem twice_against (x : ∀ i, A i) (i j : I) (z : A j) :
    (B i).op (R.spread (R.spread x) i) (R.F i j z) = (B i).op (x i) (R.F i j z) := by
  rw [R.spread_against,R.one_side,(B j).skew,R.spread_against, map_neg,R.anti,R.triple,
    (B i).skew (x i) _, R.remove]

theorem spread_square (x y : ∀ i, A i) :
    (product B).op (R.spread (R.spread x)) y = (product B).op x y := by
  funext i
  rw [product_op,product_op]
  rcases R.cover i with hc|hc
  · let L := ((B i).op (R.spread (R.spread x) i)).eqLocus ((B i).op (x i))
    have he : (⨆ j, range (R.F i j)) ≤ L := by
      apply iSup_le
      rintro j _ ⟨z,rfl⟩
      exact R.twice_against _ _ _ _
    rw [hc] at he
    exact he (show y i ∈ ⊤ from trivial)
  rw [hc,hc]

theorem reversal : (product B).Reversal R.spread :=
  ⟨R.spread_anti,R.spread_square⟩

end Flow
end Holant.Cartan
