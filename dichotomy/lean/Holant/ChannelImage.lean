import Holant.ChannelDense

/-!
# Two-sided image control

A normalized lift is the identity on the image of its underlying
matrix when the prescribed rank is attained. The same statement on
adjoints fixes the kernel, and the two choices can be multiplied.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Register

open Matrix Interpolation
open scoped Kronecker MatrixOrder ComplexOrder

variable {X Y Z W K : Type}

variable {I : Type} [Fintype I] [DecidableEq I]


open Rank

variable [Fintype X] [DecidableEq X] {P M N A : Op X}

/-- A rank bound turns a right inverse on the compressed space into a
retraction onto the entire image. -/
theorem normal_fix (hp : P * P = P) (h : Through P M) (hr : M.rank ≤ P.rank) :
    normal P M * M = M := by
  have hm : M.rank ≤ (M * P).rank := by
    have he := Matrix.rank_mul_eq_right_of_isUnit_det (corner P M) P
      ((Matrix.isUnit_iff_isUnit_det _).mp h)
    rw [corner_right hp,Matrix.mul_assoc] at he
    exact hr.trans (he.ge.trans (rank_mul_le_right _ _))
  apply Matrix.mulVec_injective
  funext v
  have hv : M *ᵥ v ∈ LinearMap.range (M * P).mulVecLin := by
    rw [range_equal hm]
    exact ⟨v,rfl⟩
  obtain ⟨x,hx⟩ := hv
  change (M * P) *ᵥ x = M *ᵥ v at hx
  rw [← Matrix.mulVec_mulVec,← hx,Matrix.mulVec_mulVec,normal_self hp h]

theorem corner_inverse_unit (hp : P * P = P) (h : Through P A) :
    Through P (corner P A)⁻¹ := by
  have he : corner P A * corner P (corner P A)⁻¹ = 1 := by
    rw [corner_mul hp]
    have hh : P * (A * P * (corner P A)⁻¹) = P := normal_left hp h
    rw [corner,hh,hp,add_sub_cancel]
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have ht := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_one] at ht
  exact isUnit_of_mul_isUnit_right (ht.symm ▸ isUnit_one :
    IsUnit ((corner P A).det * (corner P (corner P A)⁻¹).det))

theorem through_join (hp : P * P = P) (h : Through P A) (hr : A.rank ≤ P.rank)
    (hn : Through P (N * A)) (hm : Through P (A * M)) :
    Through P (N * A * M) := by
  have he : N*A*P*(corner P A)⁻¹*P*(A*M) = N*A*M := by
    have ha : A * P * (corner P A)⁻¹ * P * A = A := by
      change normal P A * P * A = A
      rw [normal_right hp h,normal_fix hp h hr]
    calc
      _ = N * (A * P * (corner P A)⁻¹ * P * A) * M := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [ha]
  have hu := (show IsUnit (corner P (N*A)) from hn).mul
    (show IsUnit (corner P (corner P A)⁻¹) from corner_inverse_unit hp h)
  have hv := hu.mul (show IsUnit (corner P (A*M)) from hm)
  rw [corner_mul hp,corner_mul hp,he] at hv
  exact hv

/-- Return matrices are taken from one concrete monoid, with no access
to its linear span. -/
def Seen (R : Submonoid (Op X)) (M : Op X) :=
  tab M ∈ cone (tab '' (R : Set (Op X)))

variable {R : Submonoid (Op X)}

theorem seen (h : A ∈ R) : Seen R A := subset_cone _ ⟨A,h,rfl⟩

theorem Seen.mul (ha : Seen R A) (hm : Seen R M) : Seen R (A * M) := by
  unfold Seen
  apply right_cone M _ ha
  rintro B ⟨V,hv,hV⟩
  apply left_cone B _ hm
  rintro C ⟨U,hu,hU⟩
  rw [← tab_inj hV,← tab_inj hU]
  exact seen (R.mul_mem hv hu)

theorem Seen.pow (ha : Seen R A) (n : ℕ) : Seen R (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact seen R.one_mem
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Seen.hull_powers (ha : Seen R A)
    (he : tab M ∈ hull (Set.range fun n : ℕ => tab (A ^ (n+1)))) :
    Seen R M := by
  refine cone_mono ?_ (hull_le_cone _ he)
  rintro _ ⟨n,rfl⟩
  exact ha.pow _

theorem Seen.normal (hp : P * P = P) (hp' : Seen R P) (hm : Seen R M) (h : Through P M) :
    Seen R (normal P M) :=
  (hm.mul hp').hull_powers (normal_hull hp h)

omit [Fintype X] [DecidableEq X] in
theorem star_evaluation (f : MvPolynomial (X × X) ℂ) :
    Regular (fun v => star (MvPolynomial.eval (tab (mat v)ᴴ) f)) := by
  induction f using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (Regular.const (I := X × X) (star a))
  | add f g hf hg => simpa only [map_add,star_add] using hf.add hg
  | mul_X f p hf =>
    simpa only [map_mul,star_mul',MvPolynomial.eval_X,tab,mat,conjTranspose_apply,
      of_apply,star_star] using hf.mul (Regular.var (p.2,p.1))

omit [Fintype X] [DecidableEq X] in
theorem adjoint_dense {S : Set (Op X)} (h : tab M ∈ cone (tab '' S)) :
    tab Mᴴ ∈ cone (tab '' (Matrix.conjTranspose '' S)) := by
  intro f hf
  have hz := (star_evaluation f).transfer h
  suffices he : star (MvPolynomial.eval (tab (mat (tab M))ᴴ) f) = 0 from star_eq_zero.mp he
  apply hz
  rintro _ ⟨a,_,⟨N,hn,rfl⟩,rfl⟩
  change star (MvPolynomial.eval (tab (a • N)ᴴ) f) = 0
  rw [Matrix.conjTranspose_smul,star_eq_zero]
  exact hf _ ⟨star a,_,⟨_,⟨N,hn,rfl⟩,rfl⟩,rfl⟩

end Holant.Channel.Register