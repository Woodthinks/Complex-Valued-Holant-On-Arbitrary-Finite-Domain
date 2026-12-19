import Holant.ClassicalToralBond
import Holant.ClassicalToralMatch

/-!
# Uniqueness of a pair under product transport

Two factorizations of the same nonzero ket across a fixed pair differ
by a single nonzero scalar. A witness is any complementary tuple on
which the ket has a nonzero coefficient.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli
namespace Change.Paired

open Matrix Channel Gauge Bundle
open scoped MatrixOrder ComplexOrder Classical

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {f : Config D → ℂ} {i j : I} (Q : Paired f i j)

variable {g : Config D → ℂ}

theorem parallel (R : Paired g i j) (U : ∀ t, Op (D t)) (hg : g ≠ 0)
    {c : ℂ} (e : g = c • (kron U *ᵥ f)) :
    ∃ d : ℂ, d ≠ 0 ∧ R.W = d • Q.transformed U := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hg
  let M := (one D j).add i (by simp [Q.distinct])
  let N := view D (Other i j)
  let z := N.read a
  change g a ≠ 0 at ha
  have hn := ha
  rw [R.value] at ha
  have hr : R.v z ≠ 0 := right_ne_zero_of_mul ha
  rw [e,Pi.smul_apply,smul_eq_mul,Q.change_pair] at hn
  have hq : Q.spectator U z ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
  refine ⟨c * Q.spectator U z / R.v z,
    div_ne_zero (mul_ne_zero (left_ne_zero_of_mul hn) hq) hr,?_⟩
  ext x y
  let a' := (M.split N rfl).symm ((x,y),z)
  obtain ⟨h,hz⟩ := M.read_split N rfl (x,y) z
  change (a' i,a' j) = (x,y) at h
  obtain ⟨hx,hy⟩ := Prod.mk.inj h
  change N.read a' = z at hz
  have he := (congrFun e a').symm.trans (R.value a')
  rw [Pi.smul_apply,smul_eq_mul,Q.change_pair,hx,hy] at he
  change c * (Q.transformed U x y * Q.spectator U (N.read a')) =
    R.W x y * R.v (N.read a') at he
  rw [hz] at he
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hr,← he]
  ring

end Change.Paired

namespace Slot.Toral

open Matrix Channel Gauge
open scoped MatrixOrder ComplexOrder Classical

variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  {M : Matrix X Y ℂ}

theorem Proportional.scale (h : Proportional M) {c : ℂ} (hc : c ≠ 0) :
    Proportional (c • M) := by
  obtain ⟨d,hd,he,hf⟩ := h
  refine ⟨_,mul_pos (Slot.Array.scaled hc) hd,?_,?_⟩
  · rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,he,smul_smul,smul_smul,
      mul_assoc]
  rw [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,hf,smul_smul,smul_smul,
    mul_comm (star c)]

theorem Proportional.frame (h : Proportional M) (U : Rot X) (V : Rot Y) :
    Proportional (U.val * M * V.valᵀ) := by
  obtain ⟨d,hd,he,hf⟩ := h
  refine ⟨d,hd,?_,?_⟩
  · rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc V.valᵀ,← Matrix.transpose_mul,rot_left,Matrix.transpose_one,
      Matrix.one_mul,Matrix.mul_assoc,← Matrix.mul_assoc M,he,Matrix.smul_mul,
      Matrix.one_mul,Matrix.mul_smul,rot_right]
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_transpose_eq_transpose_conjTranspose,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ U.valᴴ,rot_left,Matrix.mul_one,
    Matrix.mul_assoc _ Mᴴ,hf,Matrix.mul_smul,Matrix.mul_one, Matrix.smul_mul,
    ← Matrix.transpose_mul,rot_right,Matrix.transpose_one]

end Slot.Toral

end Holant.Pauli

