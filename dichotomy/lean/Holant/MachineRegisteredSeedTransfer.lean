import Holant.MachineRegisteredSeedSupports
import Holant.MachineRegisteredSeedConjugate

set_option autoImplicit false
set_option maxHeartbeats 640000
noncomputable section

namespace Holant.Oracle.Chart.Seed
open Matrix JointFrame
open scoped Classical

variable {I L Ω : Type} [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] [Field Ω]
  {D : I → Type} {E : L → Type}
  [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]
  [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)] [∀ k,Nonempty (E k)]

namespace Gauge

variable {x : (∀ i,D i) → Ω} {y : (∀ k,E k) → Ω} {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x y free valid number letter word U V)

variable (faithful : Faithful x free) {i : I} (hi : free i)

include faithful hi

theorem projected_up (P : Matrix (D i × D i) (D i × D i) Ω) (seen : Projected x i free P) :
    Projected y (number i) valid (h.lineMap i P) := by
  obtain ⟨A,R,found,inv,rfl⟩ := seen
  exact ⟨h.letterMap i A,h.letterMap i R,(h.detected_iff faithful hi A).mp found,
    h.letter_inverse i A R inv,h.line_projector i A R⟩

theorem projected_exists (M : Matrix (E (number i) × E (number i)) (E (number i) × E (number i)) Ω) :
    Projected y (number i) valid M ↔
      ∃ P,Projected x i free P ∧ h.lineMap i P = M := by
  constructor
  · rintro ⟨A,R,found,inv,rfl⟩
    let B := h.letterPull i A
    let C := h.letterPull i R
    have first : h.letterMap i B = A := h.letter_right i A
    have second : h.letterMap i C = R := h.letter_right i R
    have seen := (h.detected_iff faithful hi B).mpr (first.symm ▸ found)
    have pair : C * B = 1 := by
      apply h.letter_injective i
      rw [h.letter_mul,first,second,h.letter_one,inv]
    exact ⟨projector B C,⟨B,C,seen,pair,rfl⟩,by rw [h.line_projector,first,second]⟩
  · rintro ⟨P,seen,rfl⟩
    exact h.projected_up faithful hi P seen

theorem projected_iff (P : Matrix (D i × D i) (D i × D i) Ω) :
    Projected x i free P ↔ Projected y (number i) valid (h.lineMap i P) := by
  refine ⟨h.projected_up faithful hi P,?_⟩
  intro found
  obtain ⟨Q,hit,eq⟩ := (h.projected_exists faithful hi _).mp found
  exact h.line_injective i eq ▸ hit

end Gauge
end Holant.Oracle.Chart.Seed
