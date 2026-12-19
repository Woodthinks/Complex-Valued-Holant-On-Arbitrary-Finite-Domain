import Holant.ChannelFlagPower
import Holant.ClassicalKron

/-!
# Slotwise powers of a product marginal

The identification of the product eigenbasis only uses intertwining.
Repeated eigenvalues and coincident products need no separation assumption.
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


variable {I : Type} [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]

open Change

omit [DecidableEq I] [∀ i, Fintype (T i)] in
theorem kron_diagonal (p : ∀ i, T i → ℂ) :
    kron (fun i => Matrix.diagonal (p i)) = Matrix.diagonal (fun x => ∏ i, p i (x i)) := by
  ext x y
  rw [kron,Matrix.of_apply,Matrix.diagonal_apply]
  split
  next h => rw [h]; simp
  next h =>
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact Matrix.diagonal_apply_ne _ hj

def productRot (U : ∀ i, Rot (T i)) : Rot (Config T) :=
  ⟨kron (fun i => (U i).val), Matrix.mem_unitaryGroup_iff'.mpr
    (kron_iso _ (fun i => Matrix.mem_unitaryGroup_iff'.mp (U i).property))⟩

theorem kron_rotated (U : ∀ i, Rot (T i)) (p : ∀ i, T i → ℂ) :
    rotateDiagonal (productRot U) (fun x => ∏ i, p i (x i)) =
      kron (fun i => rotateDiagonal (U i) (p i)) := by
  simp only [rotateDiagonal,Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
    productRot,← kron_diagonal,kron_star,kron_mul]

theorem powers {M : Op (Config T)} {A : ∀ i, Op (T i)} {z : ℂ}
    (hm : M.PosSemidef) (ha : ∀ i, (A i).PosSemidef)
    (e : M = z • Change.kron A) (s : ℝ) :
    powerAt hm s = powerSpecialization s z • Change.kron (fun i => powerAt (ha i) s) := by
  let U := fun i => (ha i).isHermitian.eigenvectorUnitary
  let p : ∀ i, T i → ℂ := fun i j => (ha i).isHermitian.eigenvalues j
  have hp (i : I) : rotateDiagonal (U i) (p i) = A i :=
    (ha i).isHermitian.spectral_theorem.symm
  let q : Config T → ℂ := fun x => ∏ i, p i (x i)
  have eq : rotateDiagonal (productRot U) (z • q) = M := by
    rw [rotateDiagonal_smul,e]
    unfold q
    rw [kron_rotated]
    simp only [hp]
  have hpow : powerSpecialization s ∘ (z • q) = powerSpecialization s z •
      (fun x : Config T => ∏ i, (powerSpecialization s ∘ p i) (x i)) := by
    funext x
    simp only [q,Pi.smul_apply,smul_eq_mul,Function.comp_apply,map_mul,map_prod]
  rw [power_rotate hm _ _ eq,hpow,rotateDiagonal_smul,kron_rotated]
  simp only [fun i => power_rotate (ha i) (U i) (p i) (hp i) s]

end Positive
end Holant.Channel.Filtration