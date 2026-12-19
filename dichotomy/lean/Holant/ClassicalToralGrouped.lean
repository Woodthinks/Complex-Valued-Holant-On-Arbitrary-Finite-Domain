import Holant.ClassicalToralColumn
import Holant.ClassicalToralReady

/-!
# Restriction of an incidence product to the slot product

Each incidence contributes one scalar and a product of its internal
filters. The scalars multiply once per incidence, including those
with no remaining position.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
noncomputable section

namespace Holant.Pauli
namespace Slot.Array

open Matrix Channel Change
open scoped MatrixOrder ComplexOrder Classical

variable {H : Type} [Fintype H] [DecidableEq H]
  {B J : H → Type} [∀ t, Fintype (B t)]
  {E : ∀ t, J t → Op (B t)} (L : ∀ t, Grid (E t))
  (a : Config J) (U : ∀ t, Op (B t)) (F : ∀ i, Op (Row L a i)) (c : H → ℂ)

omit [DecidableEq H] in
theorem flatten :
    kron F = (kron (X := Grouped L a) (Y := Grouped L a)
      (fun t => kron (X := (L t).T (a t)) (Y := (L t).T (a t))
        (fun i => F ⟨t,i⟩))).submatrix (group L a) (group L a) := by
  ext x y
  simp only [kron, Matrix.of_apply, Matrix.submatrix_apply, Positions, Fintype.prod_sigma]
  rfl

theorem grouped_filter (h : ∀ t, U t * (L t).V (a t) =
    (L t).V (a t) * (c t • kron (X := (L t).T (a t)) (Y := (L t).T (a t))
      (fun i => F ⟨t,i⟩))) :
    kron U * chart L a = chart L a * ((∏ t, c t) • kron F) := by
  rw [chart, Matrix.mul_smul, flatten, Matrix.submatrix_mul_equiv, kron_mul,
    ← Matrix.submatrix_id_id (kron U), ← Matrix.submatrix_mul _ _ id id _ Function.bijective_id,
    kron_mul]
  ext x y
  simp only [Matrix.submatrix_apply, kron, Matrix.of_apply, h, Matrix.mul_smul,
    Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

theorem restricted_filter (f : Config B → ℂ) (hu : ∀ t, (U t)ᴴ = U t)
    (hf : ∀ i, (F i)ᴴ = F i) (h : ∀ t, U t * (L t).V (a t) =
    (L t).V (a t) * (c t • kron (X := (L t).T (a t)) (Y := (L t).T (a t))
      (fun i => F ⟨t,i⟩))) :
    localKet L (kron U *ᵥ f) a = star (∏ t, c t) • (kron F *ᵥ localKet L f a) := by
  have e := congrArg Matrix.conjTranspose (grouped_filter L a U F c h)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    kron_star, kron_star, funext hu, funext hf] at e
  rw [localKet,localKet,Matrix.mulVec_mulVec,e,Matrix.smul_mul,
    Matrix.smul_mulVec,Matrix.mulVec_mulVec]

end Slot.Array

end Holant.Pauli

