import Holant.ChannelFlagLink

/-!
# Averaging splittings of a filtration

Conjugate a splitting by the link on the right and by its associated
graded on the left. This action does not see a scalar on the link.
Every image of the identity is unitriangular, and an average of them
is again unitriangular.
-/

set_option autoImplicit false
noncomputable section
namespace Holant.Channel.Filtration
namespace Link

open Matrix Finset
open scoped Classical

variable {K X Y Z : Type} [Field K] [Fintype X] [Fintype Y] [Fintype Z]
  [DecidableEq X] [DecidableEq Y] [DecidableEq Z] {u : X → ℝ} {v : Y → ℝ} {w : Z → ℝ}

def Near (u : X → ℝ) (M : Matrix X X K) :=
  Down u u M ∧ grade u u M = 1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem grade_down (A : Matrix Y X K) : Down u v (grade u v A) := by
  intro j i h
  by_contra hn
  simp [grade,ne_of_gt (lt_of_not_ge hn)] at h

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem grade_twice (A : Matrix Y X K) : grade u v (grade u v A) = grade u v A := by
  ext j i
  by_cases e : v j = u i <;> simp [grade,e]

omit [Fintype X] in
theorem grade_one (u : X → ℝ) : grade u u (1 : Matrix X X K) = 1 := by
  exact Triangular.cut_one u

omit [Fintype X] in
theorem near_one (u : X → ℝ) : Near u (1 : Matrix X X K) := by
  refine ⟨?_,grade_one u⟩
  intro i j h
  by_cases e : i = j
  · rw [e]
  simp [e] at h

theorem det_grade {A : Matrix X X K} (ha : Down u u A) :
    (grade u u A).det = A.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  refine sum_congr rfl fun e _ => congrArg (_ * ·) ?_
  by_cases h : ∀ i, A (e i) i ≠ 0
  · refine prod_congr rfl fun i _ => ?_
    have he : u (e i) = u i := by
      by_contra hn
      have hl := sum_lt_sum (fun j _ => ha _ _ (h j)) ⟨i,mem_univ i,(ha _ _ (h i)).lt_of_ne hn⟩
      rw [Equiv.sum_comp] at hl
      exact lt_irrefl _ hl
    simp [grade,he]
  push Not at h
  obtain ⟨i,hi⟩ := h
  rw [prod_eq_zero (mem_univ i) (by simp [grade,hi]),prod_eq_zero (f := fun j => A (e j) j) (mem_univ i) hi]

theorem Near.unit {M : Matrix X X K} (h : Near u M) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det,← det_grade h.1,h.2,Matrix.det_one]
  exact isUnit_one

def transport (u : X → ℝ) (v : Y → ℝ) (A : Map K X Y) (M : Matrix X X K) :=
  grade u v A.val * M * A.back

theorem transport_comp {A : Map K X Y} {B : Map K Y Z} (ha : Filtered u v A)
    (hb : Filtered v w B) (M : Matrix X X K) :
    transport u w (B.comp A) M = transport v w B (transport u v A M) := by
  simp only [transport,Map.comp,grade_mul hb.1 ha.1,Matrix.mul_assoc]

theorem transport_near {A : Map K X Y} (ha : Filtered u v A)
    {M : Matrix X X K} (h : Near u M) : Near v (transport u v A M) := by
  refine ⟨((grade_down _).mul h.1).mul ha.2,?_⟩
  rw [transport,grade_mul ((grade_down _).mul h.1) ha.2,grade_mul (grade_down _) h.1,
    grade_twice,h.2,Matrix.mul_one,← grade_mul ha.1 ha.2,A.val_back,grade_one]

theorem transport_refl (u : X → ℝ) (M : Matrix X X K) :
    transport u u (Map.refl K X) M = M := by
  change grade u u (1 : Matrix X X K) * M * 1 = M
  rw [grade_one,one_mul,mul_one]

theorem transport_inv {A : Map K X Y} (ha : Filtered u v A) (M : Matrix X X K) :
    transport v u A.inv (transport u v A M) = M := by
  rw [← transport_comp ha (show Filtered v u A.inv from ⟨ha.2,ha.1⟩)]
  simp [transport,Map.comp,Map.inv,A.back_val,grade_one]

def mean (s : Finset (Matrix X X K)) :=
  ((s.card : K)⁻¹) • (∑ M ∈ s, M)

omit [Fintype X] in
theorem near_mean {s : Finset (Matrix X X K)} (h : ∀ M ∈ s, Near u M)
    (hn : (s.card : K) ≠ 0) : Near u (mean s) := by
  have e (i j : X) : mean s i j = (s.card : K)⁻¹ * ∑ M ∈ s, M i j := by
    simp [mean,Matrix.sum_apply]
  constructor
  · intro i j he
    rw [e] at he
    obtain ⟨M,hM,hn⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul he)
    exact (h M hM).1 i j hn
  ext i j
  by_cases he : u i = u j
  · rw [grade,Matrix.of_apply,ite_eq_left he,e]
    have ht (M : Matrix X X K) (hm : M ∈ s) : M i j = (1 : Matrix X X K) i j := by
      simpa only [grade,Matrix.of_apply,ite_eq_left he] using
        congrArg (fun z : Matrix X X K => z i j) (h M hm).2
    rw [sum_congr rfl ht,sum_const,nsmul_eq_mul,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  simp [grade,he,show i ≠ j from fun e => he (congrArg u e)]


theorem follows (A : Map K X Y) (M : Matrix X X K) :
    transport u v A M * A.val = grade u v A.val * M := by
  rw [transport,Matrix.mul_assoc _ A.back,A.back_val,Matrix.mul_one]

theorem projective {A B : Map K X Y} {c : K} (h : A.val = c • B.val)
    (M : Matrix X X K) : transport u v A M = transport u v B M := by
  have e : grade u v A.val = c • grade u v B.val := by
    ext j i
    by_cases he : v j = u i <;> simp [grade,h,he]
  have g : transport u v A M * A.val = transport u v B M * A.val := by
    rw [follows,e,h,Matrix.mul_smul,follows,Matrix.smul_mul]
  have k := congrArg (fun N : Matrix Y X K => N*A.back) g
  simpa only [Matrix.mul_assoc,A.val_back,mul_one] using k

theorem transport_mean (A : Map K X Y) (s : Finset (Matrix X X K)) :
    transport u v A (mean s) = (s.card : K)⁻¹ • ∑ M ∈ s, transport u v A M := by
  rw [mean,transport,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  rfl


end Link
end Holant.Channel.Filtration