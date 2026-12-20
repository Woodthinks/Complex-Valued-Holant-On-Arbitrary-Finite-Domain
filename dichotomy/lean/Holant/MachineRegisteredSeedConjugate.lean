import Holant.MachineRegisteredSeedLetters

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

theorem projector_conjugate {A : Type} [Fintype A] (U V M R : Matrix A A Ω) :
    stack U V * projector M R * stack V U =
      projector (U * M * V) (U * R * V) := by
  have val (S T : Matrix A A Ω) (a b : A × A) :
      stack S T a b = S a.1 b.1 * T b.2 a.2 := rfl
  have first (a b : A × A) :
      (stack U V * projector M R) a b =
        (Fintype.card A : Ω)⁻¹ * (U * M * V) a.1 a.2 * R b.2 b.1 := by
    simp only [val,Matrix.mul_apply,Fintype.sum_prod_type,projector,Matrix.of_apply,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl
  ext a b
  rw [Matrix.mul_apply]
  simp only [first]
  simp only [val,Fintype.sum_prod_type,projector,Matrix.of_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

omit [Fintype I] [DecidableEq I] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem line_projector (i : I) (A R : Matrix (D i) (D i) Ω) :
    h.lineMap i (projector A R) = projector (h.letterMap i A) (h.letterMap i R) := by
  have e : (projector A R).submatrix ((letter i).symm.prodCongr (letter i).symm)
      ((letter i).symm.prodCongr (letter i).symm) =
      projector (A.submatrix (letter i).symm (letter i).symm)
        (R.submatrix (letter i).symm (letter i).symm) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [projector,Matrix.submatrix_apply,Equiv.prodCongr_apply,Matrix.of_apply,
      Fintype.card_congr (letter i)]
    rfl
  unfold lineMap letterMap
  dsimp only
  rw [e,projector_conjugate]

omit [Fintype I] [DecidableEq I] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)] [∀ (k : L), Nonempty (E k)] in
theorem line_injective (i : I) : Function.Injective (h.lineMap i) := by
  intro P Q eq
  let e := (letter i).symm.prodCongr (letter i).symm
  let u := stack (U (number i)) (V (number i))
  let v := stack (V (number i)) (U (number i))
  have left : v * u = 1 := by
    unfold v u
    rw [stack_mul,(h.inverse (number i)).2,stack_one]
  have undo (A : Matrix (D i × D i) (D i × D i) Ω) :
      v * h.lineMap i A * u = A.submatrix e e := by
    change v * (u * A.submatrix e e * v) * u = _
    rw [← Matrix.mul_assoc v,← Matrix.mul_assoc v,left,Matrix.one_mul,
      Matrix.mul_assoc _ v,left,Matrix.mul_one]
  have same := (undo P).symm.trans ((congrArg (fun R => v * R * u) eq).trans (undo Q))
  ext a b
  have equal := congrArg (fun M : Matrix (E (number i) × E (number i)) (E (number i) × E (number i)) Ω => M (e.symm a) (e.symm b)) same
  simpa only [Matrix.submatrix_apply,e.apply_symm_apply] using equal

end Gauge
end Holant.Oracle.Chart.Seed
