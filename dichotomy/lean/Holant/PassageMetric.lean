import Holant.CartanProduct
import Holant.TorusLabels
import Holant.WeightMean

/-! Centering removes exactly the common scalar direction, so that an
isolated port has no nontrivial test. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Weight
open Finset
open scoped Classical
variable {D X : Type} [Fintype D] [Fintype X] (V : Submodule ℝ (D → ℝ)) (p : D → ℝ)

def expect : (D → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, p i * u i
  map_add' x y := by simp [mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

def centered := V ⊓ LinearMap.ker (expect p)

variable {V p} {a : X → D} {U : Submodule ℝ (X → ℝ)}

omit [Fintype D] in
theorem onLabels_inj {x y : D → ℝ} (hx : x ∈ onLabels U a) (hy : y ∈ onLabels U a)
    (h : ∀ i, x (a i) = y (a i)) : x = y := by
  funext d
  by_cases hd : d ∈ Set.range a
  · obtain ⟨i,rfl⟩ := hd
    exact h i
  rw [hx.2 _ hd,hy.2 _ hd]

omit [Fintype D] in
theorem faithful_marginal {w : X → ℝ} (hw : ∀ i, 0 < w i)
    (x : D → ℝ) (hx : x ∈ onLabels U a) (d : D)
    (hd : marginal a w d = 0) : x d = 0 := by
  apply hx.2
  rintro ⟨i,rfl⟩
  exact (lt_of_lt_of_le (hw i) (point_le a w (fun j => (hw j).le) i)).ne' hd

@[instance_reducible] def covariance (hn : ∀ i, 0 ≤ p i)
    (hz : ∀ x ∈ V, ∀ i, p i = 0 → x i = 0) : Cartan.Form (centered V p) where
  inner x y := ∑ i, p i * (x.val i * y.val i)
  conj_inner_symm x y := by
    simp only [starRingEnd_apply,star_trivial]
    exact sum_congr rfl fun i _ => by rw [mul_comm (x.val i)]
  re_inner_nonneg x := sum_nonneg fun i _ => mul_nonneg (hn i) (mul_self_nonneg _)
  add_left x y z := by simp [add_mul,mul_add,sum_add_distrib]
  smul_left x y r := by
    simp only [SetLike.val_smul,Pi.smul_apply,smul_eq_mul,
      starRingEnd_apply,star_trivial,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  definite x hx := by
    apply Subtype.ext
    funext i
    have he := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hn j) (mul_self_nonneg (x.val j)))).mp hx i (mem_univ i)
    rcases mul_eq_zero.mp he with hp|hm
    · exact hz x x.property.1 i hp
    exact mul_self_eq_zero.mp hm

end Holant.Weight
