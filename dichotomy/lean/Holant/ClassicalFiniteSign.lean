import Holant.ClassicalFinitePolar

/-!
# Label-preserving unitary conjugation

A matrix preserving each part of a labelled decomposition commutes with
the associated diagonal sign matrices. This property passes to its
unitary polar factor.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli
namespace FiniteForm

open Matrix Channel Gauge
open scoped Classical

variable {X L : Type} [Fintype X] [DecidableEq X]

def Preserves (ℓ : X → L) (M : Op X) : Prop :=
  ∀ x y, ℓ x ≠ ℓ y → M x y = 0

def reflection (ℓ : X → L) (t : L) : Rot X := by
  refine ⟨diagonal (fun x => if ℓ x = t then (1 : ℂ) else -1),
    Matrix.mem_unitaryGroup_iff'.mpr ?_⟩
  ext i j
  rw [Matrix.star_eq_conjTranspose,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  by_cases e : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.one_apply_eq]
    split <;> simp
  rw [Matrix.diagonal_apply_ne _ (Ne.symm e),star_zero,zero_mul,Matrix.one_apply_ne e]

theorem preserves_iff (ℓ : X → L) (M : Op X) :
    Preserves ℓ M ↔ ∀ t, (reflection ℓ t).val * M = M * (reflection ℓ t).val := by
  constructor
  · intro h t
    ext i j
    simp only [reflection,Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases e : ℓ i = ℓ j
    · rw [e,mul_comm]
    rw [h _ _ e,mul_zero,zero_mul]
  · intro h i j e
    have q := congrArg (fun N => N i j) (h (ℓ i))
    simp only [reflection,Matrix.diagonal_mul,Matrix.mul_diagonal,ite_true,
      ite_eq_right (Ne.symm e),one_mul,mul_neg_one] at q
    linear_combination q / 2

theorem Preserves.polar_eq {ℓ : X → L} {M : Op X} (e : Preserves ℓ M) (h : IsUnit M) :
    Preserves ℓ (polar M h).val :=
  (preserves_iff _ _).mpr fun t => polar_intertwine _ h _ _ ((preserves_iff _ _).mp e t)

end FiniteForm

end Holant.Pauli

