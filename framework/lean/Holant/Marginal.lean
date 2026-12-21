import Holant.Covers
import Mathlib.Tactic.NormNum

/-! The unnormalised three-bundle test of Section 3. All products below are
written in coordinates. In particular the left and right contractions act on
different indices, even when Y and Z happen to be the same type. -/

set_option autoImplicit false
noncomputable section
namespace Holant.Marginal

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

abbrev Tensor (A B C : Type) := A → B → C → ℂ

variable (t : Tensor X Y Z)

def joint (y : Y) (z : Z) (v : Y) (w : Z) : ℂ :=
  ∑ i, t i y z * star (t i v w)

def first (y v : Y) : ℂ := ∑ z, joint t y z v z
def second (z w : Z) : ℂ := ∑ y, joint t y z y w

def lhs (y : Y) (z : Z) (v : Y) (w : Z) : ℂ :=
  ∑ i, ∑ j, first t y i * joint t i z v j * second t j w

def rhs (y : Y) (z : Z) (v : Y) (w : Z) : ℂ :=
  ∑ i, ∑ j, second t z j * joint t y j i w * first t i v

def Pass : Prop := ∀ y z v w, lhs t y z v w = rhs t y z v w

omit [Fintype Y] [Fintype Z] in
theorem joint_hermitian (y : Y) (z : Z) (v : Y) (w : Z) :
    star (joint t y z v w) = joint t v w y z := by
  simp [joint, mul_comm]

omit [Fintype Y] [Fintype Z] in
theorem joint_scale (a : ℂ) (y : Y) (z : Z) (v : Y) (w : Z) :
    joint (a • t) y z v w = (a * star a) * joint t y z v w := by
  simp only [joint, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intros
  ring

omit [Fintype Y] in
theorem first_scale (a : ℂ) (y v : Y) :
    first (a • t) y v = (a * star a) * first t y v := by
  simp only [first, joint_scale, Finset.mul_sum]

omit [Fintype Z] in
theorem second_scale (a : ℂ) (z w : Z) :
    second (a • t) z w = (a * star a) * second t z w := by
  simp only [second, joint_scale, Finset.mul_sum]

theorem lhs_scale (a : ℂ) (y : Y) (z : Z) (v : Y) (w : Z) :
    lhs (a • t) y z v w = (a * star a)^3 * lhs t y z v w := by
  simp only [lhs, first_scale, second_scale, joint_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intros
  ring

theorem rhs_scale (a : ℂ) (y : Y) (z : Z) (v : Y) (w : Z) :
    rhs (a • t) y z v w = (a * star a)^3 * rhs t y z v w := by
  simp only [rhs, first_scale, second_scale, joint_scale, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intros
  ring

theorem pass_scale (a : ℂ) (ha : a ≠ 0) : Pass (a • t) ↔ Pass t := by
  have hn := pow_ne_zero 3 (mul_ne_zero ha (star_ne_zero.mpr ha))
  simp only [Pass, lhs_scale, rhs_scale, mul_right_inj' hn]

theorem pass_of_diagonal
    (h : ∀ y z v w, (y ≠ v ∨ z ≠ w) → joint t y z v w = 0) : Pass t := by
  have h₁ (i j : Y) (hne : i ≠ j) : first t i j = 0 :=
    Finset.sum_eq_zero fun k _ => h _ _ _ _ (.inl hne)
  have h₂ (i j : Z) (hne : i ≠ j) : second t i j = 0 :=
    Finset.sum_eq_zero fun k _ => h _ _ _ _ (.inr hne)
  intro y z v w
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  by_cases a : y = i
  · subst i
    by_cases b : v = y
    · subst v
      by_cases c : z = j
      · subst j
        by_cases d : w = z
        · subst w; ring
        · rw [h₂ _ _ (Ne.symm d), h _ _ _ _ (.inr (Ne.symm d))]
          ring
      · rw [h₂ _ _ c, h _ _ _ _ (.inr c)]
        ring
    · rw [h₁ _ _ (Ne.symm b), h _ _ _ _ (.inl (Ne.symm b))]
      ring
  · rw [h₁ _ _ a, h _ _ _ _ (.inl a)]
    ring

/-- A stronger easy case: both partial traces are scalar on the whole space. -/
theorem pass_of_scalar [DecidableEq Y] [DecidableEq Z] (a b : ℂ)
    (hp : ∀ i j, first t i j = if i = j then a else 0)
    (hq : ∀ i j, second t i j = if i = j then b else 0) : Pass t := by
  intro y z v w
  simp [lhs, rhs, hp, hq, ite_mul, mul_ite]
  ring

variable {D : Type}

def split (T : (Port → D) → ℂ) : Tensor D D (D × D) :=
  fun x y z => T (Cover.args x y z.1 z.2)

def reverseSplit (T : (Port → D) → ℂ) : Tensor (D × D) D D :=
  fun x y z => T (Cover.args y z x.1 x.2)

end Holant.Marginal
