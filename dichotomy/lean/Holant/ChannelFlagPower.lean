import Holant.ClassicalNormalize

/-!
# Positive powers in paired coordinates

The spectral calculus intertwines arbitrary unitary diagonal presentations,
including on a zero summand. The transpose on the second side of a pure
pair commutes with the supported powers.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Channel.Filtration
namespace Positive

open Matrix Finset Holant.Pauli Holant.Cook.Directed
open Holant.Pauli.Conditional
open scoped Classical MatrixOrder ComplexOrder Kronecker

variable {X Y Z J : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype J]
    [DecidableEq X] [DecidableEq Y] [DecidableEq Z]
    {E : J → Op X} {D : Op X}

open Gauge Corners


theorem power_rotate (hd : D.PosSemidef) (U : Rot X) (p : X → ℂ)
    (e : rotateDiagonal U p = D) (s : ℝ) :
    powerAt hd s = rotateDiagonal U (powerSpecialization s ∘ p) := by
  let q : X → ℂ := fun i => hd.isHermitian.eigenvalues i
  have hq : rotateDiagonal hd.isHermitian.eigenvectorUnitary q = D :=
    hd.isHermitian.spectral_theorem.symm
  have h := rotated_intertwine hd.isHermitian.eigenvectorUnitary U q p
    (powerSpecialization s) (A := 1) (by rw [hq,e,Matrix.mul_one,Matrix.one_mul])
  rw [Matrix.mul_one,Matrix.one_mul] at h
  have eq : powerSpecialization s ∘ q = fun i => if hd.isHermitian.eigenvalues i = 0
      then (0 : ℂ) else (hd.isHermitian.eigenvalues i ^ s : ℝ) :=
    funext fun i => powerSpecialization_real s (hd.eigenvalues_nonneg i)
  rw [eq] at h
  exact h

def dualRot (U : Rot X) : Rot X := ⟨U.val.map star, Matrix.map_star_mem_unitaryGroup_iff.mpr U.2⟩

theorem rotate_transpose (U : Rot X) (p : X → ℂ) :
    rotateDiagonal (dualRot U) p = (rotateDiagonal U p)ᵀ := by
  have ht : (dualRot U).valᴴ = U.valᵀ := by
    ext x y
    simp [dualRot]
  rw [rotateDiagonal,rotateDiagonal,Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,Matrix.star_eq_conjTranspose,
    Matrix.transpose_mul,Matrix.transpose_mul,Matrix.diagonal_transpose,
    Matrix.conjTranspose_transpose,Matrix.mul_assoc,ht]
  rfl

theorem power_transpose (hd : D.PosSemidef) (s : ℝ) :
    powerAt hd.transpose s = (powerAt hd s)ᵀ := by
  let U := hd.isHermitian.eigenvectorUnitary
  let p : X → ℂ := fun i => hd.isHermitian.eigenvalues i
  have e : rotateDiagonal U p = D := hd.isHermitian.spectral_theorem.symm
  rw [power_rotate hd U p e,power_rotate hd.transpose (dualRot U) p
      (by rw [rotate_transpose,e]),rotate_transpose]

theorem power_scaled {A : Op X} {c : ℂ} (hd : D.PosSemidef)
    (ha : A.PosSemidef) (e : D = c • A) (s : ℝ) :
    powerAt hd s = powerSpecialization s c • powerAt ha s := by
  simpa only [Matrix.mul_one,Matrix.one_mul] using
    scaled_intertwine hd ha c (A := 1) (by rw [e,Matrix.mul_one,Matrix.one_mul]) s

theorem positive_specialization {c : ℂ} (hc : 0 < c) (s : ℝ) :
    0 < powerSpecialization s c := by
  change 0 < if c = 0 then 0 else ((‖c‖ ^ s : ℝ) : ℂ)
  rw [ite_eq_right hc.ne']
  exact Complex.pos_iff.mpr ⟨Real.rpow_pos_of_pos (norm_pos_iff.mpr hc.ne') _,rfl⟩

end Positive
end Holant.Channel.Filtration