import Holant.MachineRegisteredSeedPackets

/-! Exact comparison between the finite-field seed test and the intrinsic
projectors before coordinate changes and padding. -/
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

variable {J₀ J : Type} [Field J₀] [Fintype J₀] [Field J] [Fintype J]
  [Algebra J₀ J] [Algebra J₀ Ω] [IsAlgClosed Ω]
  {θ : J →+* Ω} {x : (∀ i,D i) → Ω} {f : (∀ k,E k) → J}
  {free : I → Prop} {valid : L → Prop}
  {number : I ↪ L} {letter : ∀ i,D i ≃ E (number i)}
  {word : (∀ i,D i) ≃ (∀ k,E k)}
  {U V : ∀ k,Matrix (E k) (E k) Ω}
  (h : Gauge x (θ ∘ f) free valid number letter word U V)

theorem descended_projected (faithful : Faithful x free)
    (invertible : InvertibleLetters x free) {m : ℕ} (packets : Packets x free m)
    (one : 1 ≤ m) (given : ∀ i,free i → LineWords x i free)
    (fixed : ∀ z,(θ ∘ f) z ^ Fintype.card J₀ = (θ ∘ f) z)
    (degree : m.factorial ∣ Module.finrank J₀ J)
    (units : ∀ k,valid k → (Fintype.card (E k) : Ω) ≠ 0) {i : I} (hi : free i) :
    (∀ M : Matrix (E (number i) × E (number i)) (E (number i) × E (number i)) J,
      Projected f (number i) valid M ↔
        ∃ P,Projected x i free P ∧ h.lineMap i P = M.map θ) ∧
    (∀ P,Projected x i free P →
      ∃ M : Matrix (E (number i) × E (number i)) (E (number i) × E (number i)) J,
        M.map θ = h.lineMap i P ∧ Projected f (number i) valid M) := by
  obtain ⟨inverse,small⟩ := h.packet_data faithful invertible packets one
  have lines := line_descents θ (θ ∘ f) valid fixed degree inverse small
  have words := h.word_data faithful hi (given i hi)
  have validAt := (h.matchFree i).mp hi
  constructor
  · intro M
    exact (Seed.projected_iff θ f (number i) valid validAt units lines words M).trans
      (h.projected_exists faithful hi _)
  · intro P seen
    exact Seed.projected_down θ f (number i) valid validAt units lines words
      (h.projected_up faithful hi P seen)
end Gauge
end Holant.Oracle.Chart.Seed
