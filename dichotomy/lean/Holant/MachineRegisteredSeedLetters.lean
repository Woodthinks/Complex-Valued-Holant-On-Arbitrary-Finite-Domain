import Holant.MachineRegisteredSeedGauge

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] [∀ i,Nonempty (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

omit [Fintype I] [DecidableEq I] [∀ i,Nonempty (D i)] [∀ k,Nonempty (E k)]

omit [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] in
theorem letter_left (i : I) (A : Matrix (D i) (D i) Ω) :
    h.letterPull i (h.letterMap i A) = A := by
  unfold letterPull letterMap
  simp only [Matrix.mul_assoc,(h.inverse (number i)).2,Matrix.mul_one]
  rw [← Matrix.mul_assoc,(h.inverse (number i)).2,Matrix.one_mul]
  ext
  simp

omit [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] in
theorem letter_right (i : I) (B : Matrix (E (number i)) (E (number i)) Ω) :
    h.letterMap i (h.letterPull i B) = B := by
  have pull : (h.letterPull i B).submatrix (letter i).symm (letter i).symm =
      V (number i) * B * U (number i) := by
    ext
    simp [letterPull]
  unfold letterMap
  rw [pull]
  simp only [Matrix.mul_assoc,(h.inverse (number i)).1,Matrix.mul_one]
  rw [← Matrix.mul_assoc,(h.inverse (number i)).1,Matrix.one_mul]

omit [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] in
theorem letter_injective (i : I) : Function.Injective (h.letterMap i) :=
  (show Function.LeftInverse (h.letterPull i) (h.letterMap i) from h.letter_left i).injective

omit [(i : I) → Fintype (D i)] in
theorem letter_one (i : I) : h.letterMap i 1 = 1 := by
  rw [letterMap,Matrix.submatrix_one_equiv,Matrix.mul_one,(h.inverse (number i)).1]

omit [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] in
theorem letter_smul (i : I) (a : Ω) (A : Matrix (D i) (D i) Ω) :
    h.letterMap i (a • A) = a • h.letterMap i A := by
  unfold letterMap
  have equiv : (a • A).submatrix (letter i).symm (letter i).symm =
      a • A.submatrix (letter i).symm (letter i).symm := rfl
  rw [equiv,Matrix.mul_smul,Matrix.smul_mul]

omit [(i : I) → DecidableEq (D i)] in
theorem letter_mul (i : I) (A B : Matrix (D i) (D i) Ω) :
    h.letterMap i (A * B) = h.letterMap i A * h.letterMap i B := by
  unfold letterMap
  rw [← Matrix.submatrix_mul_equiv A B (letter i).symm (letter i).symm (letter i).symm]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (V (number i)) (U (number i)),(h.inverse (number i)).2,Matrix.one_mul]

omit [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)] in
theorem letter_ne (i : I) (A : Matrix (D i) (D i) Ω) :
    h.letterMap i A ≠ 0 ↔ A ≠ 0 := by
  have zero : h.letterMap i 0 = 0 := by simpa using h.letter_smul i 0 1
  rw [← zero,ne_eq,ne_eq,(h.letter_injective i).eq_iff]

omit [∀ i,Fintype (D i)] in
theorem letter_nonscalar (i : I) (A : Matrix (D i) (D i) Ω) :
    (∀ a : Ω,h.letterMap i A ≠ a • (1 : Matrix (E (number i)) (E (number i)) Ω)) ↔
      ∀ a : Ω,A ≠ a • (1 : Matrix (D i) (D i) Ω) := by
  apply forall_congr'
  intro a
  have eq := h.letter_smul i a 1
  rw [h.letter_one] at eq
  rw [← eq,ne_eq,ne_eq,(h.letter_injective i).eq_iff]

theorem letter_inverse (i : I) (A R : Matrix (D i) (D i) Ω) (inv : R * A = 1) :
    h.letterMap i R * h.letterMap i A = 1 := by
  rw [← h.letter_mul,inv,h.letter_one]

omit [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] in
theorem letter_move (i : I) (A : Matrix (D i) (D i) Ω) :
    h.letterMap i A * U (number i) =
      U (number i) * A.submatrix (letter i).symm (letter i).symm := by
  rw [letterMap,Matrix.mul_assoc,(h.inverse (number i)).2,Matrix.mul_one]

end Gauge
end Holant.Oracle.Chart.Seed
