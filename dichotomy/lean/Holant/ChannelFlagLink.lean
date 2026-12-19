import Holant.ChannelFlagShear
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Filtered transports between different carriers

A link is an invertible rectangularly indexed matrix with an explicit
inverse. A bijection of coordinate sets, obtained from the determinant,
aligns the two height lists if their sums agree.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}

structure Map (K X Y : Type) [Field K] [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] where
  val : Matrix Y X K
  back : Matrix X Y K
  val_back : val * back = 1
  back_val : back * val = 1

def Down (u : X → ℝ) (v : Y → ℝ) (A : Matrix Y X K) :=
  ∀ j i, A j i ≠ 0 → v j ≤ u i

def grade (u : X → ℝ) (v : Y → ℝ) (A : Matrix Y X K) :=
  Matrix.of fun j i => if v j = u i then A j i else 0

def Filtered (u : X → ℝ) (v : Y → ℝ) (A : Map K X Y) :=
  Down u v A.val ∧ Down v u A.back

def Map.refl (K X : Type) [Field K] [Fintype X] [DecidableEq X] : Map K X X :=
  ⟨1,1,one_mul _,one_mul _⟩

def Map.inv (A : Map K X Y) : Map K Y X :=
  ⟨A.back,A.val,A.back_val,A.val_back⟩

def Map.comp (B : Map K Y Z) (A : Map K X Y) : Map K X Z :=
  ⟨B.val * A.val,A.back * B.back,
    by rw [Matrix.mul_assoc,← Matrix.mul_assoc A.val,A.val_back,Matrix.one_mul,B.val_back],
    by rw [Matrix.mul_assoc,← Matrix.mul_assoc B.back,B.back_val,Matrix.one_mul,A.back_val]⟩

theorem Map.card_le (A : Map K X Y) : Fintype.card X ≤ Fintype.card Y := by
  rw [← Matrix.rank_one (R := K) (n := X),← A.back_val]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

def Map.square (A : Map K X Y) (e : X ≃ Y) : (Matrix X X K)ˣ where
  val := A.val.submatrix e id
  inv := A.back.submatrix id e
  val_inv := by
    change A.val.submatrix e (Equiv.refl X) * A.back.submatrix (Equiv.refl X) e = 1
    rw [submatrix_mul_equiv,A.val_back,
      submatrix_one _ e.injective]
  inv_val := by
    rw [submatrix_mul_equiv,A.back_val]
    rfl

theorem Map.matching (A : Map K X Y) : ∃ e : X ≃ Y, ∀ i, A.val (e i) i ≠ 0 := by
  let t := Fintype.equivOfCardEq (A.card_le.antisymm A.inv.card_le)
  let M := A.square t
  have hm : M.val.det ≠ 0 := by
    have h := congrArg Matrix.det M.val_inv
    rw [Matrix.det_mul,Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  rw [Matrix.det_apply'] at hm
  obtain ⟨e,_,he⟩ := exists_ne_zero_of_sum_ne_zero hm
  refine ⟨e.trans t,fun i h => he ?_⟩
  exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) h)

theorem Map.filtered (A : Map K X Y) (ha : Down u v A.val)
    (he : ∑ j, v j = ∑ i, u i) : Filtered u v A := by
  obtain ⟨e,hn⟩ := A.matching
  have h (i : X) : v (e i) = u i := by
    by_contra h
    have g := sum_lt_sum (fun k _ => ha _ _ (hn k))
      ⟨i,mem_univ i,(ha _ _ (hn i)).lt_of_ne h⟩
    rw [e.sum_comp,he] at g
    exact lt_irrefl _ g
  have ht : Triangular.Down u u (A.square e).val :=
    fun i j hj => (h i).symm.le.trans (ha _ _ hj)
  refine ⟨ha,fun i j hj => ?_⟩
  obtain ⟨k,rfl⟩ := e.surjective j
  rw [h]
  exact (Triangular.down_iso ht).2 i k hj

variable {A : Matrix Y X K} {B : Matrix Z Y K}

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Z] in
theorem Down.mul (hb : Down v w B) (ha : Down u v A) : Down u w (B*A) := by
  intro k i h
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (hb _ _ (left_ne_zero_of_mul hj)).trans (ha _ _ (right_ne_zero_of_mul hj))

theorem Filtered.comp {A : Map K X Y} {B : Map K Y Z} (hb : Filtered v w B)
    (ha : Filtered u v A) : Filtered u w (B.comp A) :=
  ⟨hb.1.mul ha.1,ha.2.mul hb.2⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] [Fintype X] [Fintype Z] in
theorem grade_mul (hb : Down v w B) (ha : Down u v A) :
    grade u w (B*A) = grade v w B * grade u v A := by
  ext k i
  by_cases he : w k = u i
  · simp only [grade,Matrix.of_apply,ite_eq_left he,Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    by_cases h₁ : B k j = 0
    · simp [h₁]
    by_cases h₂ : A j i = 0
    · simp [h₂]
    have e := (hb _ _ h₁).antisymm ((ha _ _ h₂).trans_eq he.symm)
    rw [ite_eq_left e,ite_eq_left (e.symm.trans he)]
  · rw [Matrix.mul_apply,sum_eq_zero]
    · simp [grade,he]
    intro j _
    by_cases e : w k = v j
    · simp [grade,show v j ≠ u i from fun h => he (e.trans h)]
    simp [grade,e]


end Link
end Holant.Channel.Filtration