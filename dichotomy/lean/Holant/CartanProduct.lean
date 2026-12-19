import Holant.CartanSimultaneous

/-! Products of compact real brackets with the sum inner product. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Cartan
open LinearMap Module
open scoped RealInnerProductSpace Classical
variable {E : Type} [AddCommGroup E] [Module ℝ E]

abbrev Form (E : Type) [AddCommGroup E] [Module ℝ E] := InnerProductSpace.Core ℝ E

namespace Form
variable (Q : Form E)
theorem symm (x y : E) : Q.inner x y = Q.inner y x := Q.conj_inner_symm y x

theorem add_right (x y z : E) :
    Q.inner x (y+z) = Q.inner x y + Q.inner x z := by
  rw [symm Q x, Q.add_left, symm Q x y, symm Q x z]

theorem ext {x y : E} (h : ∀ z, Q.inner x z = Q.inner y z) : x = y := by
  apply sub_eq_zero.mp
  apply Q.definite
  have he := Q.add_left (x-y) y (x-y)
  rw [sub_add_cancel,h] at he
  exact (add_right_cancel (he.symm.trans (zero_add _).symm))

def evaluate (z : E) : E →ₗ[ℝ] ℝ where
  toFun x := Q.inner x z
  map_add' x y := Q.add_left x y z
  map_smul' r x := Q.smul_left x z r

theorem sum {J : Type} [Fintype J] (x : J → E) (z : E) :
    Q.inner (∑ i, x i) z = ∑ i, Q.inner (x i) z := map_sum (evaluate Q z) x _

theorem sum_right {J : Type} [Fintype J] (x : J → E) (z : E) :
    Q.inner z (∑ i, x i) = ∑ i, Q.inner z (x i) := by
  rw [symm Q z,sum]
  exact Finset.sum_congr rfl fun i _ => symm Q _ _

end Form

variable {I : Type} {A : I → Type} [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)]

@[instance_reducible] def productForm [Fintype I] (Q : ∀ i, Form (A i)) : Form (∀ i, A i) where
  inner x y := ∑ i, (Q i).inner (x i) (y i)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply,star_trivial]
    exact Finset.sum_congr rfl fun i _ => Form.symm (Q i) _ _
  re_inner_nonneg x := Finset.sum_nonneg fun i _ => (Q i).re_inner_nonneg (x i)
  add_left x y z := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (Q i).add_left _ _ _
  smul_left x y c := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (Q i).smul_left _ _ _
  definite x hx := by
    funext i
    apply (Q i).definite
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
      (show 0 ≤ (Q i).inner (x i) (x i) from (Q i).re_inner_nonneg (x i)))).mp hx _ (Finset.mem_univ i)

def product (B : ∀ i, Brackets (A i)) : Brackets (∀ i, A i) where
  op := LinearMap.mk₂ ℝ (fun x y i => (B i).op (x i) (y i))
    (fun _ _ _ => funext fun _ => by simp)
    (fun _ _ _ => funext fun _ => by simp)
    (fun _ _ _ => funext fun _ => by simp)
    (fun _ _ _ => funext fun _ => by simp)
  skew _ _ := funext fun i => (B i).skew _ _
  double _ _ h := funext fun i => (B i).double _ _ (congrFun h i)
  central _ _ _ h g := funext fun i => (B i).central _ _ _ (congrFun h i) (congrFun g i)

theorem product_op (B : ∀ i, Brackets (A i)) (x y : ∀ i, A i) (i : I) :
    (product B).op x y i = (B i).op (x i) (y i) := rfl

end Holant.Cartan
