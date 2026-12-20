import Holant.MachineTerminalPortSlotGauge

/-! Extend a product of local gauges to a larger word whose additional
coordinates have one letter. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace Holant.Oracle.Chart.Weyl
open Matrix
open scoped Classical

variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Field K] {A : I → Type} {B : J → Type}
  [∀ i,Fintype (A i)] [∀ j,Fintype (B j)]
  (number : I ↪ J) (letter : ∀ i,A i ≃ B (number i))

/-- The physical gauge at a named axis and the identity at padding. -/
def expandedGauge (H : ∀ i,Matrix (A i) (A i) K) (j : J) : Matrix (B j) (B j) K :=
  if h : ∃ i,number i = j then
    let i := Classical.choose h
    let e : A i ≃ B j := (letter i).trans (Equiv.cast (congrArg B (Classical.choose_spec h)))
    (H i).submatrix e.symm e.symm
  else 1

omit [DecidableEq I] [Fintype J] [(i : I) → Fintype (A i)] [(j : J) → Fintype (B j)] in
theorem expandedGauge_at (H : ∀ i,Matrix (A i) (A i) K) (i : I) :
    expandedGauge number letter H (number i) =
      (H i).submatrix (letter i).symm (letter i).symm := by
  unfold expandedGauge
  rw [dite_eq_left ⟨i,rfl⟩]
  have read (k : I) (hk : number k = number i) :
      let e := (letter k).trans (Equiv.cast (congrArg B hk))
      (H k).submatrix e.symm e.symm =
        (H i).submatrix (letter i).symm (letter i).symm := by
    obtain rfl := number.injective hk
    rfl
  exact read _ (Classical.choose_spec (show ∃ k,number k = number i from ⟨i,rfl⟩))

omit [DecidableEq I] [Fintype J] [∀ i,Fintype (A i)] [∀ j,Fintype (B j)] in
theorem expandedGauge_absent (H : ∀ i,Matrix (A i) (A i) K) (j : J)
    (absent : ∀ i,number i ≠ j) : expandedGauge number letter H j = 1 := by
  simp [expandedGauge,not_exists.mpr absent]

omit [DecidableEq I] [Fintype J] in
theorem expandedGauge_inverse (H Z : ∀ i,Matrix (A i) (A i) K)
    (inverse : ∀ i,H i * Z i = 1) (j : J) :
    expandedGauge number letter H j * expandedGauge number letter Z j = 1 := by
  by_cases hit : ∃ i,number i = j
  · obtain ⟨i,rfl⟩ := hit
    rw [expandedGauge_at,expandedGauge_at,Matrix.submatrix_mul_equiv,inverse,
      Matrix.submatrix_one_equiv]
  · have absent : ∀ i,number i ≠ j := by simpa using hit
    rw [expandedGauge_absent number letter H j absent,
      expandedGauge_absent number letter Z j absent,Matrix.one_mul]

variable (word : (∀ i,A i) ≃ (∀ j,B j))
  (coordinates : ∀ x i,word x (number i) = letter i (x i))
  (padding : ∀ j,(∀ i,number i ≠ j) → Subsingleton (B j))

include coordinates padding in
omit [DecidableEq I] [∀ i,Fintype (A i)] [∀ j,Fintype (B j)] in
theorem expandedGauge_kron (H : ∀ i,Matrix (A i) (A i) K) :
    (kron (expandedGauge number letter H)).submatrix word word = kron H := by
  let present (j : J) := ∃ i,number i = j
  let idx : I ≃ {j : J // present j} := Equiv.ofBijective
    (fun i => ⟨number i,⟨i,rfl⟩⟩)
    ⟨fun i k h => number.injective (congrArg Subtype.val h),
      fun j => by obtain ⟨i,hi⟩ := j.property; exact ⟨i,Subtype.ext hi⟩⟩
  ext x y
  change (∏ j,expandedGauge number letter H j (word x j) (word y j)) = ∏ i,H i (x i) (y i)
  rw [← Fintype.prod_subtype_mul_prod_subtype present]
  have actual : (∏ j : {j // present j},expandedGauge number letter H j.val
      (word x j.val) (word y j.val)) = ∏ i,H i (x i) (y i) := by
    symm
    apply Fintype.prod_equiv idx
    intro i
    change H i (x i) (y i) = expandedGauge number letter H (number i)
      (word x (number i)) (word y (number i))
    rw [expandedGauge_at,coordinates,coordinates]
    simp
  have extra : (∏ j : {j // ¬present j},expandedGauge number letter H j.val
      (word x j.val) (word y j.val)) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have absent : ∀ i,number i ≠ j.val := by simpa [present] using j.property
    let _ := padding j.val absent
    rw [expandedGauge_absent number letter H j.val absent,Subsingleton.elim (word x j.val) (word y j.val)]
    simp
  rw [actual,extra,mul_one]

include coordinates padding in
theorem expandedGauge_mulVec (H : ∀ i,Matrix (A i) (A i) K)
    (f : (∀ i,A i) → K) :
    (kron (expandedGauge number letter H) *ᵥ (fun y => f (word.symm y))) =
      (fun y => (kron H *ᵥ f) (word.symm y)) := by
  funext y
  obtain ⟨x,rfl⟩ := word.surjective y
  unfold Matrix.mulVec dotProduct
  rw [← word.sum_comp]
  apply Finset.sum_congr rfl
  intro z hz
  have h := congrFun (congrFun (expandedGauge_kron number letter word coordinates padding H) x) z
  simpa [Matrix.submatrix_apply] using congrArg (· * f z) h

end Holant.Oracle.Chart.Weyl
