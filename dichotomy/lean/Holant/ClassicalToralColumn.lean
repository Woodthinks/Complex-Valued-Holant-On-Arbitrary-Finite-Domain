import Holant.ClassicalToralAdapt
import Holant.TorusView

/-!
# Product views of a rotated block

Only nonzero amplitudes need be followed through the changes of coordinates.
A supported tuple of slots has a supported preimage whose incidence factors
are all nonzero in the corresponding views.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace Holant.Pauli
namespace Slot.Array

open Matrix Channel Gauge Change
open scoped MatrixOrder ComplexOrder Classical

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J K : H → Type} [∀ t, Fintype (B t)] [∀ t, Fintype (K t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (a : Config J) (F : ∀ t i, Rot ((L t).T (a t) i))

abbrev rotations (i : Positions L) : Rot (Row L a i) := F i.1 i.2

omit [DecidableEq H] in
theorem grouped_kron :
    kron (fun i => (rotations L a F i).val) =
      (kron (X := Grouped L a) (Y := Grouped L a)
        (fun t => kron (fun i => (F t i).val))).submatrix (group L a) (group L a) := by
  ext x y
  simp only [kron, Matrix.of_apply, Matrix.submatrix_apply, Positions, Fintype.prod_sigma]
  rfl

variable (U : ∀ t, Matrix (B t) (K t) ℂ)

omit [∀ t, Fintype (K t)] in
theorem grouped_view :
    (kron U)ᴴ * (chart L a * kron (fun i => (rotations L a F i).val)) =
    (kron (X := K) (Y := Grouped L a) (fun t =>
      Toral.view (U t) ((L t).V (a t)) (F t))).submatrix id (group L a) := by
  rw [chart, grouped_kron, Matrix.submatrix_mul_equiv, kron_mul,
    ← Matrix.submatrix_id_id (kron U)ᴴ, ← Matrix.submatrix_mul _ _ id id _ Function.bijective_id, kron_star, kron_mul]
  rfl

theorem has_source (g : Config K → ℂ) (c : ℂ) (x : Config (Row L a))
    (h : Torus.turn (rotations L a F) (c • localKet L (kron U *ᵥ g) a) x ≠ 0) :
    ∃ y, g y ≠ 0 ∧ ∀ t, Toral.view (U t) ((L t).V (a t)) (F t)
      (y t) (group L a x t) ≠ 0 := by
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at h
  have hh := right_ne_zero_of_mul h
  change (kron (fun i => (rotations L a F i).valᴴ) *ᵥ
    ((chart L a)ᴴ *ᵥ (kron U *ᵥ g))) x ≠ 0 at hh
  rw [← kron_star, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_conjTranspose (kron U),
    ← Matrix.conjTranspose_mul, grouped_view] at hh
  obtain ⟨y,_,hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  refine ⟨y, right_ne_zero_of_mul hy, ?_⟩
  have hw := left_ne_zero_of_mul hy
  dsimp only at hw
  rw [Matrix.conjTranspose_apply, star_ne_zero, Matrix.submatrix_apply, kron, Matrix.of_apply,
    Finset.prod_ne_zero_iff] at hw
  exact fun t => hw t (Finset.mem_univ t)

end Slot.Array

end Holant.Pauli

