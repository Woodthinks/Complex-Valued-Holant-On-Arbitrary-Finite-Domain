import Holant.ResidueIntrinsicReadout

/-! Descent from a physical line certificate to one matrix over the search field. -/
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


theorem projects_line {m : ℕ}
    {line : ∀ i,Matrix (D i × D i) (D i × D i) Ω → Prop}
    (exactness : ExactLines x free line m)
    (one : 1 ≤ m) (fixed : ∀ z,(θ ∘ f) z ^ Fintype.card J₀ = (θ ∘ f) z)
    (degree : m.factorial ∣ Module.finrank J₀ J)
    (units : ∀ k,valid k → (Fintype.card (E k) : Ω) ≠ 0)
    {i : I} (hi : free i) {P : Matrix (D i × D i) (D i × D i) Ω} (seen : line i P) :
    ∃ H : Matrix (E (number i) × E (number i)) (E (number i) × E (number i)) J,
      H.map θ = h.lineMap i P ∧ Projected f (number i) valid H :=
  (h.descended_projected exactness.faithful exactness.invertible exactness.packets
    one exactness.words fixed degree units hi).2 P ((exactness.exact_iff i hi P).mpr seen)

end Gauge
end Holant.Oracle.Chart.Seed
