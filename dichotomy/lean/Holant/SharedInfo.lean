import Holant.SharedPolar
import Holant.SharedFaithful
import Holant.SharedFilter

/-! A single filter exposes a direction to the logarithm of its new density. -/
set_option autoImplicit false
noncomputable section
namespace Holant.Pauli.Change
open Channel Matrix Finset Bundle
open scoped MatrixOrder ComplexOrder Kronecker Classical
variable {I X Y Z : Type} [Fintype I] [DecidableEq I]
    {B : I → Type} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {s t u : Finset I} [Fintype X] [Fintype Y] [Fintype Z]

open Gauge Mixing
variable [DecidableEq X] {f : Config B → ℂ} {c : ℂ} {p q : X → ℝ} {t : ℝ}
    {U : Rot X}

theorem filtered_info (A : Bundle B s X) (hc : c ≠ 0) (hp : ∀ i, 0 < p i)
    (he : realRotate U p = reduced f A)
    (ht : ∀ i j, p i * Real.exp (t * q i) = p j * Real.exp (t * q j) → q i = q j)
    (hf : (reduced f A).PosDef)
    (hg : (reduced (filterMap A (filterAt U q t) c f) A).PosDef) :
    let D := reduced (filterMap A (filterAt U q t) c f) A
    (∀ Z, Commute Z D → Commute Z (filterAt U q t)) ∧
      supportedLog D = Real.log (Complex.normSq c) • (1 : Op X) +
        (supportedLog (reduced f A) + t • realRotate U q) := by
  have h : reduced (filterMap A (filterAt U q t) c f) A =
      realRotate U (fun i => Complex.normSq c * (p i * Real.exp (t*q i))) := by
    change reduced (c • slot _ _ _) A = _
    rw [reduced_smul,reduced_slot,← he,filtered_density]
  rw [h] at hg ⊢
  rw [← he] at hf ⊢
  refine ⟨fun Z hz => commutes_of_refinement ?_ hz,filtered_log U p q t c hp hc hf hg⟩
  intro i j hij
  rw [ht i j (mul_left_cancel₀ (Complex.normSq_pos.mpr hc).ne' hij)]

end Holant.Pauli.Change
