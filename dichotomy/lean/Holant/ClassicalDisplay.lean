import Holant.ClassicalCartesian
import Holant.ClassicalOrdinary

/-!
# Partial classical registers on physical placements

A table is represented by the weighted sum of its orthogonal sectors.
The spectrum on the unused complement is zero. The available identity
of this algebra is the sum of its sectors. The inverse rank function
corrects the multiplicities in each physical trace.
-/

set_option autoImplicit false
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker

namespace Display

open Conditional

variable {A B I J : Type} [Fintype I] [Fintype J] [Fintype A] [Fintype B]
  {E : I → Op A} {F : J → Op B}

def diag (E : I → Op A) (f : I → ℂ) := ∑ i, f i • E i

omit [Fintype A] in
theorem diag_one (E : I → Op A) : diag E (fun _ => 1) = ∑ i, E i := by
  simp [diag]

theorem diag_mul (h : Sectors E) (f g : I → ℂ) :
    diag E f * diag E g = diag E (fun i => f i * g i) := by
  rw [diag,diag,diag,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Matrix.smul_mul,Matrix.mul_smul,h.idem,smul_smul]
  intro j _ hji
  rw [Matrix.smul_mul,Matrix.mul_smul,h.orth _ _ (Ne.symm hji),smul_zero,smul_zero]

theorem diag_adj (h : Sectors E) (f : I → ℂ) :
    (diag E f)ᴴ = diag E (fun i => star (f i)) := by
  simp only [diag,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,h.adj]

theorem diag_pos (h : Sectors E) {f : I → ℂ} (hf : ∀ i, 0 ≤ f i) :
    (diag E f).PosSemidef :=
  Matrix.posSemidef_sum _ fun i _ => (h.positive i).smul (hf i)

variable [DecidableEq A]

theorem diag_zero (h : Sectors E) {f : I → ℂ} (hf : ∀ i, 0 < f i) :
    powerAt (diag_pos h (fun i => (hf i).le)) 0 = diag E (fun _ => 1) := by
  rw [diag_one]
  exact ((h.support _ (fun i => (hf i).ne')).eq_powerAt _).symm

theorem diag_inv (h : Sectors E) {f : I → ℂ} (hf : ∀ i, 0 < f i) :
    powerAt (diag_pos h (fun i => (hf i).le)) (-1) = diag E (fun i => (f i)⁻¹) := by
  let hp := diag_pos h (fun i => (hf i).le)
  have he : powerAt hp 1 * diag E (fun i => (f i)⁻¹) = powerAt hp 0 := by
    rw [powerAt_one,diag_mul h,diag_zero h hf]
    simp only [mul_inv_cancel₀ (hf _).ne']
  have ht := congrArg (powerAt hp (-1) * ·) he
  rw [← Matrix.mul_assoc,powerAt_mul,neg_add_cancel,powerAt_mul,add_zero,
    diag_zero h hf,diag_mul h] at ht
  simp only [one_mul] at ht
  exact ht.symm

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D]
  {G : Bundle C} {S : Set (Gate G D)} {P : Placement C D A}

structure Code (S : Set (Gate G D)) (P : Placement C D A) (E : I → Op A) : Prop where
  sectors : Sectors E
  copy : (P.pair P).Allows S (Register.control E E)

omit [DecidableEq A] in
theorem Code.ranks (h : Code S P E) :
    P.Allows S (diag E fun i => trace (E i)) := by
  have hv := h.copy.left
  rw [Register.control,left_sum] at hv
  simp only [left_tensor] at hv
  exact hv

variable [DecidableEq D] [Nonempty D]

theorem Code.one (h : Code S P E) (H : Physical S) :
    P.Allows S (diag E (fun _ => 1)) := by
  rw [← diag_zero h.sectors h.sectors.strict]
  exact H.supported_power _ h.ranks _

theorem Code.correct (h : Code S P E) (H : Physical S) :
    P.Allows S (diag E (fun i => (trace (E i))⁻¹)) := by
  rw [← diag_inv h.sectors h.sectors.strict]
  exact H.supported_power _ h.ranks _

end Display

end Holant.Pauli

