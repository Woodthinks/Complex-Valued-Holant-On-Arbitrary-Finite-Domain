import Holant.ClassicalMassStages

/-!
# Bounded spectra of unnormalized slot marginals

One reference position fixes the reciprocal of the normalization
factor. Its trace then restores the original scale on every subset.
-/

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section

namespace Holant.Pauli

open Matrix Channel
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace Mass

open Change Filtration.Spectra

variable {I : Type} [Fintype I] [DecidableEq I] {D : I → Type}
  [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] [∀ i, DecidableEq (D i)]
  {g : Config D → ℂ} {Z : Set ℂ} {n : ℕ}


def unitList (n : ℕ) (Z : Set ℂ) :=
  Set.image2 (· * ·) (multipliers n Z) (insert 0 Z)

def jointList (n : ℕ) (Z : Set ℂ) :=
  Set.image2 (· * ·) (base n Z) (insert 0 (stages n (unitList n Z) n))

theorem jointList_finite (h : Z.Finite) (n : ℕ) : (jointList n Z).Finite := by
  have hu : (unitList n Z).Finite := Set.Finite.image2 _ (multipliers_finite h n) (h.insert 0)
  exact Set.Finite.image2 _ (sums_finite (h.insert 0) n) ((stages_finite hu _ _).insert 0)

theorem joint_in (i : I) (hp : ∀ j, In Z (reduced g (Bundle.one D j)))
    (hx : Fintype.card (Config D) ≤ n) (hi : Fintype.card I ≤ n)
    {c : ℂ} (hg : NormOne (c • g))
    (hc : ∀ j s (hj : j ∉ s), Matched (reduced (c • g) ((Bundle.view D s).add j hj)))
    (s : Finset I) : In (jointList n Z) (reduced g (Bundle.view D s)) := by
  have hy : Fintype.card (D i) ≤ n := (Fintype.card_le_of_surjective _ (Bundle.one D i).onto).trans hx
  have ht := reduced_trace _ (Bundle.one D i) hg
  rw [reduced_scale] at ht
  have hm := normalized (reduced_psd _ _) (hp i) hy ht
  have hq : ∀ j, In (unitList n Z) (reduced (c • g) (Bundle.one D j)) := fun j => by
    rw [reduced_scale]
    exact (hp j).scaled (reduced_psd _ _) hm
  have hk := (stages_in hg hq hx hc s).mono (stages_mono _ _ ((Finset.card_le_univ s).trans hi))
  have hu := hk.scaled (reduced_psd _ _) ((hp i).trace_mem (reduced_psd _ _) hy)
  rw [Matrix.trace_smul,smul_eq_mul,mul_comm] at ht
  rw [reduced_scale,smul_smul,ht,one_smul] at hu
  exact hu

end Mass

end Holant.Pauli

