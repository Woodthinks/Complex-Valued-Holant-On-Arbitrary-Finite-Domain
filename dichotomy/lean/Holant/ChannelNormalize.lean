import Holant.ChannelMask
import Holant.PositiveHull

/-!
# Lifts with a prescribed compressed image

The identity is adjoined on the complementary subspace only in the
algebraic calculation. The normalized lift is in the hull of positive
products of the original return and the projection.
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

def normal (P M : Op X) := M * P * (corner P M)⁻¹

theorem corner_left (hp : P * P = P) (M : Op X) :
    P * corner P M = P * M * P := by
  rw [corner,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,hp,
    Matrix.mul_sub,Matrix.mul_one,hp,sub_self,add_zero]

theorem corner_right (hp : P * P = P) (M : Op X) :
    corner P M * P = P * M * P := by
  rw [corner,Matrix.add_mul,Matrix.mul_assoc (P*M),hp,Matrix.sub_mul,
    Matrix.one_mul,hp,sub_self,add_zero]

theorem through_left (hp : P * P = P) (h : Through P M) : Through P (P * M) := by
  have he : corner P (P * M) = corner P M := by
    rw [corner,corner,← Matrix.mul_assoc P P M,hp]
  unfold Through
  rw [he]
  exact h

theorem through_adj (hp : Pᴴ = P) (h : Through P M) : Through P Mᴴ := by
  have he : corner P Mᴴ = (corner P M)ᴴ := by
    rw [corner,corner,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,
      conjTranspose_sub,conjTranspose_one,hp,Matrix.mul_assoc]
  unfold Through
  rw [he]
  exact (show IsUnit (corner P M) from h).star

theorem normal_corner (h : Through P M) :
    normal P M * corner P M = M * P := by
  rw [normal,Matrix.nonsing_inv_mul_cancel_right _ _ ((isUnit_iff_isUnit_det _).mp h)]

theorem normal_left (hp : P * P = P) (h : Through P M) : P * normal P M = P := by
  apply (show IsUnit (corner P M) from h).mul_right_cancel
  rw [Matrix.mul_assoc,normal_corner h,corner_left hp,Matrix.mul_assoc]

theorem normal_right (hp : P * P = P) (h : Through P M) : normal P M * P = normal P M := by
  apply (show IsUnit (corner P M) from h).mul_right_cancel
  rw [Matrix.mul_assoc,corner_left hp,← corner_right hp,← Matrix.mul_assoc,
    normal_corner h,Matrix.mul_assoc,hp]

theorem normal_self (hp : P * P = P) (h : Through P M) :
    normal P M * (M * P) = M * P := by
  calc
    _ = normal P M * (P * M * P) := by
      rw [Matrix.mul_assoc P M P,← Matrix.mul_assoc (normal P M) P,normal_right hp h]
    _ = _ := by rw [← corner_right hp,← Matrix.mul_assoc,normal_corner h,Matrix.mul_assoc,hp]

theorem normal_unique (h : Through P M) (hr : N * P = N) (hm : N * (M * P) = M * P) :
    normal P M = N := by
  apply (show IsUnit (corner P M) from h).mul_right_cancel
  rw [normal_corner h,corner,Matrix.mul_add,Matrix.mul_sub,Matrix.mul_one,hr,sub_self,add_zero,
    Matrix.mul_assoc P M P,← Matrix.mul_assoc N,hr,hm]

theorem normal_base (hp : P * P = P) (h : Through P M) :
    normal P (P * M) = P :=
  normal_unique (through_left hp h) hp (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp])

theorem normal_scale (hp : P * P = P) (h : Through P M) {a : ℂ}
    (ha : Through P (a • M)) : normal P (a • M) = normal P M := by
  apply normal_unique ha (normal_right hp h)
  rw [Matrix.smul_mul,Matrix.mul_smul,normal_self hp h]

/-- The positive powers of an invertible return interpolate its inverse
before restriction to a supported input. -/
theorem inverse_hull (h : IsUnit M) :
    tab M⁻¹ ∈ hull (Set.range fun n : ℕ => tab (M ^ (n+1))) := by
  let ρ := Units.coeHom (Op X)
  have e := (positive_hull (point_regular ρ) h.unit).2
  change tab (↑(h.unit⁻¹) : Op X) ∈ _ at e
  rw [Matrix.coe_units_inv,IsUnit.unit_spec] at e
  refine hull_mono ?_ e
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  refine ⟨n,?_⟩
  simp only [point,ρ,Units.coeHom_apply,Units.val_pow_eq_pow_val,IsUnit.unit_spec]

theorem normal_hull (hp : P * P = P) (h : Through P M) :
    tab (normal P M) ∈ hull (Set.range fun n : ℕ => tab ((M * P) ^ (n+1))) := by
  unfold normal
  refine hull_substitution (f := fun v : X × X → ℂ => tab (M * P * mat v))
    (v := tab (corner P M)⁻¹)
    (S := Set.range fun n : ℕ => tab (corner P M ^ (n+1)))
    (T := Set.range fun n : ℕ => tab ((M * P) ^ (n+1)))
    (regular_left (M * P)) ?_ (inverse_hull (show IsUnit (corner P M) from h))
  rintro _ ⟨n,rfl⟩
  have he (k : ℕ) : M * P * corner P M ^ k = (M * P) ^ (k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',← Matrix.mul_assoc,Matrix.mul_assoc M P,corner_left hp,
        Matrix.mul_assoc P M,← Matrix.mul_assoc M,Matrix.mul_assoc (M * P),ih,pow_succ' _ (k+1)]
  exact subset_hull _ ⟨n+1,(congrArg tab (he (n+1))).symm⟩

end Holant.Channel.Register