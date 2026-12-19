import Holant.ClassicalScanPhase
import Holant.EmpiricalReplay
import Holant.EmpiricalValues

/-!
# Transport by products of nonzero diagonal entries

This test applies both to the change of the positive tilt and to
unitary phase correction in the same occupied basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace Holant.Pauli

open Matrix Channel Channel.Mixing Channel.Corners Gauge
open scoped ComplexOrder Classical

namespace Change

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {f g h : Config D → ℂ}

theorem ProductChange.trans (hp : ProductChange f g) (hq : ProductChange g h) :
    ProductChange f h := by
  obtain ⟨U,V,c,hc,hu,rfl⟩ := hp
  obtain ⟨P,Q,d,hd,hp,rfl⟩ := hq
  refine ⟨fun i => P i * U i,fun i => V i * Q i,d*c,mul_ne_zero hd hc,?_,?_⟩
  · intro i
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (Q i),hp,Matrix.one_mul,hu]
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,kron_mul,smul_smul]

theorem ProductChange.rotated (F : ∀ i, Rot (D i)) (z : ∀ i, D i → ℂ)
    (hz : ∀ i x, z i x ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (he : ∀ x, Torus.turn F g x = c * (∏ i, z i (x i)) * Torus.turn F f x) :
    ProductChange f g := by
  let U := fun i => rotateDiagonal (F i) (z i)
  let V := fun i => rotateDiagonal (F i) (fun x => (z i x)⁻¹)
  refine ⟨U,V,c,hc,?_,?_⟩
  · intro i
    dsimp only [V,U]
    rw [rotateDiagonal_mul,
      ← rotateDiagonal_one (F i)]
    congr 1
    exact funext fun x => inv_mul_cancel₀ (hz i x)
  have hd : Torus.turn F g =
      c • (kron (fun i => Matrix.diagonal (z i)) *ᵥ Torus.turn F f) := by
    rw [Filtration.Positive.kron_diagonal]
    funext x
    rw [Pi.smul_apply,smul_eq_mul,Matrix.mulVec_diagonal,he,mul_assoc]
  have hU : kron U = kron (fun i => (F i).val) *
      kron (fun i => Matrix.diagonal (z i)) * kron (fun i => (F i).valᴴ) := by
    rw [kron_mul,kron_mul]; rfl
  rw [hU,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,← Matrix.mulVec_smul]
  change g = kron _ *ᵥ (c • (kron _ *ᵥ Torus.turn F f))
  rw [← hd,Torus.back]

end Change
namespace Slot.Array

open Matrix Channel Gauge Change
open scoped MatrixOrder ComplexOrder Classical

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J K : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (K t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (a : Config J) (F : ∀ t i, Rot ((L t).T (a t) i))



variable (U : ∀ t, Matrix (B t) (K t) ℂ)

theorem weight_view (g g' : Config K → ℂ) (m : Config K → ℂ)
    (he : ∀ y, g' y = m y * g y)
    (x : Config (Row L a)) (d : ℂ)
    (hd : ∀ y, (∀ t, Toral.view (U t) ((L t).V (a t)) (F t)
        (y t) (group L a x t) ≠ 0) → m y = d) :
    Torus.turn (rotations L a F) (localKet L (kron U *ᵥ g') a) x =
      d * Torus.turn (rotations L a F) (localKet L (kron U *ᵥ g) a) x := by
  have read (h : Config K → ℂ) :
      Torus.turn (rotations L a F) (localKet L (kron U *ᵥ h) a) x =
        (((kron (X := K) (Y := Grouped L a) (fun t =>
          Toral.view (U t) ((L t).V (a t)) (F t))).submatrix id (group L a))ᴴ *ᵥ h) x := by
    change (kron (fun i => (rotations L a F i).valᴴ) *ᵥ
      ((chart L a)ᴴ *ᵥ (kron U *ᵥ h))) x = _
    rw [← kron_star,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      ← Matrix.conjTranspose_mul,← Matrix.conjTranspose_conjTranspose (kron U),
      ← Matrix.conjTranspose_mul,grouped_view]
  rw [read,read,Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.conjTranspose_apply,Matrix.submatrix_apply,kron,Matrix.of_apply,he]
  by_cases h : ∀ t, Toral.view (U t) ((L t).V (a t)) (F t) (y t) (group L a x t) ≠ 0
  · rw [hd _ h]
    ring
  push Not at h
  obtain ⟨t,ht⟩ := h
  rw [Finset.prod_eq_zero (Finset.mem_univ t) ht,star_zero,zero_mul,zero_mul,mul_zero]

end Slot.Array

end Holant.Pauli

