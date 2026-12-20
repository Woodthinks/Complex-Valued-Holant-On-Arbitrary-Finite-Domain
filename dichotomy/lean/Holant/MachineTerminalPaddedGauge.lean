import Holant.MachineTerminalPaddedWord
import Holant.MachineTerminalJointGauge

/-! Removing padded one-point axes from a joint product gauge leaves
one invertible matrix per actual slot and one nonzero scalar. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.JointFrame
open Matrix Weyl
open scoped Classical

variable {I K : Type} [Fintype I] [Field K]
  {d : ℕ} {A : I → Type} [∀ i,Fintype (A i)] [∀ i,Nonempty (A i)]
  (number : I ↪ Fin d) (bound : ∀ i,Fintype.card (A i) ≤ d)

local notation "s" => (paddedShape number (nativeSize bound))
local notation "e" => (paddedWordEquiv number bound)

def realSlotGauge (X : ∀ j : Fin d,Matrix (ShapeLetter s j) (ShapeLetter s j) K)
    (i : I) : Matrix (A i) (A i) K :=
  (X (number i)).submatrix (paddedLetter number bound i) (paddedLetter number bound i)

def missingSlotScale (X : ∀ j : Fin d,Matrix (ShapeLetter s j) (ShapeLetter s j) K) : K :=
  ∏ j : {j : Fin d // ¬ ∃ i,number i = j},
    X j.val ⟨0,by omega⟩ ⟨0,by omega⟩

theorem padded_gauge_reindex (X : ∀ j : Fin d,Matrix (ShapeLetter s j) (ShapeLetter s j) K) :
    (kron X).submatrix e e = missingSlotScale number bound X •
      kron (realSlotGauge number bound X) := by
  let present (j : Fin d) := ∃ i,number i = j
  let index : I ≃ {j : Fin d // present j} := Equiv.ofBijective
    (fun i => ⟨number i,⟨i,rfl⟩⟩) ⟨fun i j h => number.injective (congrArg Subtype.val h),
      fun j => by obtain ⟨i,hi⟩ := j.property; exact ⟨i,Subtype.ext hi⟩⟩
  ext a b
  change (∏ j : Fin d,X j (e a j) (e b j)) = _
  have presentProd : (∏ j : {j : Fin d // present j},X j.val (e a j.val) (e b j.val)) =
      ∏ i,X (number i) (paddedLetter number bound i (a i)) (paddedLetter number bound i (b i)) := by
    symm
    apply Fintype.prod_equiv index
    intro i
    change _ = X (number i) (nativeToPadded number bound a (number i))
      (nativeToPadded number bound b (number i))
    rw [nativeToPadded_at,nativeToPadded_at]
  have missingProd : (∏ j : {j : Fin d // ¬present j},X j.val (e a j.val) (e b j.val)) =
      missingSlotScale number bound X := by
    unfold missingSlotScale
    apply Finset.prod_congr rfl
    intro j hj
    have missing : ∀ i,number i ≠ j.val := by simpa [present] using j.property
    have shape : (s j.val).val = 0 := by
      rw [paddedShape_absent number (nativeSize bound) j.val missing]
    let _ : Unique (ShapeLetter s j.val) := by
      unfold ShapeLetter
      rw [shape]
      exact inferInstanceAs (Unique (Fin 1))
    exact congrArg₂ (X j.val) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [← Fintype.prod_subtype_mul_prod_subtype present
    (fun j => X j (e a j) (e b j)),presentProd,missingProd]
  simp only [Matrix.smul_apply,smul_eq_mul,kron,Matrix.of_apply,realSlotGauge,
    Matrix.submatrix_apply]
  ring

theorem realSlotGauge_inverse
    (X Z : ∀ j : Fin d,Matrix (ShapeLetter s j) (ShapeLetter s j) K)
    (inverse : ∀ j,X j * Z j = 1) (i : I) :
    realSlotGauge number bound X i * realSlotGauge number bound Z i = 1 := by
  rw [realSlotGauge,realSlotGauge,Matrix.submatrix_mul_equiv,inverse,Matrix.submatrix_one_equiv]

omit [∀ i,Nonempty (A i)] in
theorem missingSlotScale_mul
    (X Z : ∀ j : Fin d,Matrix (ShapeLetter s j) (ShapeLetter s j) K)
    (inverse : ∀ j,X j * Z j = 1) :
    missingSlotScale number bound X * missingSlotScale number bound Z = 1 := by
  rw [missingSlotScale,missingSlotScale,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j hj
  have shape : (s j.val).val = 0 := by
    rw [paddedShape_absent number (nativeSize bound) j.val (by simpa using j.property)]
  let _ : Unique (ShapeLetter s j.val) := by
    unfold ShapeLetter
    rw [shape]
    exact inferInstanceAs (Unique (Fin 1))
  have h := congrFun (congrFun (inverse j.val) default) default
  simp only [Matrix.mul_apply,Fintype.sum_unique,Matrix.one_apply_eq] at h
  have all (a : ShapeLetter s j.val) : a = default := Subsingleton.elim _ _
  rw [all ⟨0,by omega⟩]
  exact h

omit [∀ (i : I), Nonempty (A i)] in
theorem missingSlotScale_ne_zero
    (X Z : ∀ j : Fin d,Matrix (ShapeLetter s j) (ShapeLetter s j) K)
    (inverse : ∀ j,X j * Z j = 1) : missingSlotScale number bound X ≠ 0 := by
  exact left_ne_zero_of_mul_eq_one (missingSlotScale_mul number bound X Z inverse)

omit [∀ (i : I), Nonempty (A i)] in
theorem missingSlotScale_inv
    (X Z : ∀ j : Fin d,Matrix (ShapeLetter s j) (ShapeLetter s j) K)
    (inverse : ∀ j,X j * Z j = 1) :
    missingSlotScale number bound Z = (missingSlotScale number bound X)⁻¹ := by
  exact eq_inv_of_mul_eq_one_right (missingSlotScale_mul number bound X Z inverse)
end Holant.Oracle.Chart.JointFrame
