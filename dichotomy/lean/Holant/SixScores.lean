import Mathlib.Analysis.Real.Cardinality
import Holant.SixCircle
import Holant.SixRelations

/-! The nonzero rates on a unitary diagonal are the characters of
the signed sums. They depend on the angles modulo integral turns. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Six
open Finset
open scoped Classical
variable {I J A B : Type}

def collisions (p : I → ℂ) : Equations I := {r | rate p r.1 = rate p r.2}

theorem rate_circle (x : I → ℝ) (a : Word I) :
    rate (circle ∘ x) a = circle (score x a) := by
  simp only [rate,Function.comp_apply,score,circle_sum,circle_sub]

theorem circle_equal (x y : ℝ) : circle x = circle y ↔ ∃ k : ℤ, x - y = k := by
  rw [← circle_eq_one,circle_sub]
  conv => rhs; rw [← mul_left_inj' (circle_ne y),mul_assoc,circle_star,mul_one,one_mul]

theorem periods (x : I → ℝ) :
    ∃ v : collisions (circle ∘ x) → ℤ,
      matrix (collisions (circle ∘ x)) ℝ x = fun e => (v e : ℝ) := by
  have h (e : collisions (circle ∘ x)) : ∃ n : ℤ, score x e.val.1 - score x e.val.2 = n := by
    apply (circle_equal _ _).mp
    rw [← rate_circle,← rate_circle]
    exact e.property
  choose v hv using h
  exact ⟨v,funext hv⟩

theorem score_scale (x : I → ℝ) (a : Word I) (t : ℝ) :
    score (t • x) a = t * score x a := by
  simp only [score,Pi.smul_apply,smul_eq_mul,mul_sum,mul_sub]

theorem separates (s : I → ℝ) [Countable I] :
    ∃ t : ℝ, ∀ i j, circle (t * s i) = circle (t * s j) → s i = s j := by
  let f : (I × I) × ℤ → ℝ := fun a => (a.2 : ℝ) / (s a.1.1 - s a.1.2)
  have hf : Set.range f ≠ Set.univ := fun he =>
    Set.not_countable_univ (α := ℝ) (he ▸ Set.countable_range f)
  obtain ⟨t,ht⟩ := (Set.ne_univ_iff_exists_notMem _).mp hf
  refine ⟨t,?_⟩
  intro i j he
  obtain ⟨k,hk⟩ := (circle_equal _ _).mp he
  by_contra hn
  apply ht
  exact ⟨((i,j),k),(div_eq_iff (sub_ne_zero.mpr hn)).mpr
    (by rw [mul_sub]; exact hk.symm)⟩

end Holant.Six
