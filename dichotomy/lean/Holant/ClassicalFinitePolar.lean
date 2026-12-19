import Holant.ChannelExpansion
import Holant.SingularValue

/-!
# Unitary intertwiners respecting fixed labels

The unitary polar factor of a nonsingular intertwiner gives the same
intertwining equations. This applies simultaneously to every group element
and every reflection in a coordinate label.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped MatrixOrder ComplexOrder Classical

variable {X : Type} [Fintype X] [DecidableEq X]

theorem gram_pos (M : Op X) (h : IsUnit M) : (Mᴴ * M).PosDef :=
  (Matrix.posSemidef_conjTranspose_mul_self M).posDef_iff_isUnit.mpr (h.star.mul h)

def polar (M : Op X) (h : IsUnit M) : Rot X := by
  refine ⟨M * (root (Mᴴ * M))⁻¹, Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  have hd := root_det (gram_pos M h)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, root_star,
    Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ M]
  convert_to (root (Mᴴ * M))⁻¹ * (root (Mᴴ * M) * root (Mᴴ * M) * (root (Mᴴ * M))⁻¹) = 1
  · rw [root_sq (gram_pos M h).posSemidef]
  rw [Matrix.mul_nonsing_inv_cancel_right _ _ hd, Matrix.nonsing_inv_mul _ hd]

theorem polar_mul (M : Op X) (h : IsUnit M) :
    (polar M h).val * root (Mᴴ * M) = M :=
  Matrix.nonsing_inv_mul_cancel_right _ _ (root_det (gram_pos M h))

theorem polar_intertwine (M : Op X) (h : IsUnit M) (A B : Rot X)
    (e : B.val * M = M * A.val) : B.val * (polar M h).val = (polar M h).val * A.val := by
  have hb : B.valᴴ * B.val = 1 := Matrix.mem_unitaryGroup_iff'.mp B.property
  have hc : A.val * A.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.property
  have hG : expand A.valᴴ (Mᴴ * M) = Mᴴ * M := by
    have w := congrArg (fun X => Xᴴ * X) e.symm
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc] at w
    simp only [expand,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [w, ← Matrix.mul_assoc B.valᴴ B.val, hb, one_mul]
  have hA : A.valᴴᴴ * A.valᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose,hc]
  have w := root_expand (A := A.valᴴ) (gram_pos M h).posSemidef hA
  rw [hG, expand,Matrix.conjTranspose_conjTranspose] at w
  have com : A.val * root (Mᴴ * M) = root (Mᴴ * M) * A.val := by
    have t := congrArg (fun Z => A.val * Z) w
    rwa [← Matrix.mul_assoc,← Matrix.mul_assoc, hc, one_mul] at t
  have hd := root_det (gram_pos M h)
  suffices u : B.val * (polar M h).val * root (Mᴴ * M) =
      (polar M h).val * A.val * root (Mᴴ * M) by
    have t := congrArg (fun Z => Z * (root (Mᴴ * M))⁻¹) u
    rwa [Matrix.mul_nonsing_inv_cancel_right _ _ hd, Matrix.mul_nonsing_inv_cancel_right _ _ hd] at t
  rw [Matrix.mul_assoc, polar_mul, e, Matrix.mul_assoc, com, ← Matrix.mul_assoc, polar_mul]

end FiniteForm

end Holant.Pauli

