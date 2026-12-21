import Framework.JordanSteps

/-! Self-adjointness forces lower bounds on the indices of each contributing edge. The short block of the inverse metric is itself the inverse of the short metric. -/
set_option autoImplicit false
set_option maxHeartbeats 1230000
noncomputable section
namespace Holant.Framework.Sliding
open Matrix
variable {D : Type} (J : Chains D) [Fintype D] [DecidableEq D]
variable {M B : Matrix D D ℂ}

theorem bound_left (m : shift J*M=M*(shift J)ᵀ) (x y : D) (e : M x y≠0) :
    J.w x ≤ J.a x + J.a y := by
  suffices ∀ n (u v : D), J.a v=n → M u v≠0 → J.w u ≤ J.a u + J.a v from
    this _ x y rfl e
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v l t
    by_cases k : J.a u < J.w u
    · have p := congrArg (fun A => A (J.up u) v) m
      obtain ⟨d,r,s⟩ := J.step u k
      rw [shift_left,shift_right,ite_eq_left (by omega),s] at p
      split at p
      · rename_i a
        have q := (J.before v a).1
        have w := ih (J.a (J.down v)) (by omega) (J.up u) (J.down v) rfl (p ▸ t)
        omega
      exact (t p).elim
    omega

theorem lower (m : shift J*M=M*(shift J)ᵀ) (x y : D) (e : M x y≠0) :
    max (J.w x) (J.w y) ≤ J.a x + J.a y := by
  have a := congrArg Matrix.transpose m.symm
  rw [transpose_mul,transpose_mul,transpose_transpose] at a
  exact max_le (bound_left J m x y e) (Nat.add_comm (J.a y) (J.a x) ▸
    bound_left J (M := Mᵀ) a y x e)

theorem short_initial (s : (shift J)ᵀ*B=B*shift J) (x y : D) (k : J.w x=0)
    (e : B x y≠0) : J.a y=0 := by
  by_contra z
  obtain ⟨d,r,t⟩ := J.before y (by omega)
  have v := J.bounded y
  have p := congrArg (fun A => A x (J.down y)) s
  rw [raise_left,raise_right,ite_eq_right (by omega),ite_eq_left (by omega),t] at p
  exact e p.symm

abbrev Short := {x // J.w x=0}

def restrict (A : Matrix D D ℂ) : Matrix (Short J) (Short J) ℂ := A.submatrix Subtype.val Subtype.val

theorem inverse (s : (shift J)ᵀ*B=B*shift J) (m : shift J*M=M*(shift J)ᵀ)
    (i : B*M=1) : restrict J B * restrict J M=1 := by
  ext x y
  have p := congrArg (fun A => A x.val y.val) i
  rw [Matrix.mul_apply,Matrix.one_apply] at p
  rw [Matrix.mul_apply,Matrix.one_apply]
  simp only [← Subtype.val_inj]
  refine Eq.trans ?_ p
  apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
  · intro z t
    by_contra h
    have a := short_initial J s x.val z x.property (left_ne_zero_of_mul h)
    have b := lower J m z y.val (right_ne_zero_of_mul h)
    have c := J.bounded y.val
    have l := y.property
    exact t ⟨⟨z,by omega⟩,rfl⟩
  intro z
  rfl

end Holant.Framework.Sliding
