import Holant.ClassicalToralAdd
import Holant.ClassicalToralScalar
import Holant.ClassicalFiniteCharts

/-!
# Toral weights vanish modulo constants at every marked position

Replacing the spin in any collection of marked positions preserves the
whole toral weight of the sector. In particular this leaves unrestricted
the calibrated Pauli frames on retained positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli
namespace Sites.Toral

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly
open scoped MatrixOrder ComplexOrder Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D]
  [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {p : Σ v, I v} {W : N.Profile p} {j : W.J}

theorem mark_scalar (H : Physical S) {z : N.Kept p → ℝ} (hz : z ∈ toral (N.returnSet p) (r.Q p))
    {a : ℂ} {A : ∀ i, Op (W.L.T j i)} (ha : 0 < a) (hA : ∀ i, (A i).PosDef)
    (e : Slot.Toral.tilt (N.rotated r.Q p) z * W.L.V j = W.L.V j * (a • kron A))
    (i : W.L.I) (hi : W.Marked j i) :
    ∃ b : ℂ, A i = b • (1 : Op (W.L.T j i)) := by
  let L := W.recover j i hi
  obtain ⟨h,hc⟩ := L.physical
  apply Slot.Toral.slot_scalar H i L.T (W.L.iso j) hc (r.positive_gate hz) A hA ha
  rw [Matrix.mul_assoc,e,← Matrix.mul_assoc,W.L.iso,Matrix.one_mul]

theorem mark_constant (H : Physical S) {F : ∀ i, Rot (W.L.T j i)}
    {t : Config (W.L.T j) → N.Kept p}
    (h : Slot.Toral.Fits (N.rotated r.Q p) (W.L.V j) F (toral (N.returnSet p) (r.Q p)) t)
    {z : N.Kept p → ℝ} (hz : z ∈ toral (N.returnSet p) (r.Q p))
    (x y : Config (W.L.T j)) (he : ∀ i, ¬ W.Marked j i → x i = y i) : z (t x) = z (t y) := by
  obtain ⟨a,A,ha,hA,e⟩ := r.products W j H z hz
  have q := h.compressed (W.L.iso j) (r.occupied W j) hz e
  let B := fun i => (F i).valᴴ * A i * (F i).val
  have l (b : Config (W.L.T j)) : (Real.exp (z (t b)) : ℂ) = a * ∏ i, B i (b i) (b i) := by
    have w := congrArg (fun M => M b b) q
    rw [Matrix.diagonal_apply_eq] at w
    exact w
  apply Real.exp_injective
  apply Complex.ofReal_injective
  rw [l x,l y]
  apply congrArg (a * ·)
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : W.Marked j i
  · obtain ⟨c,hc⟩ := mark_scalar H hz ha hA e i hi
    have b : B i = c • (1 : Op (W.L.T j i)) := by
      simp only [B,hc,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,rot_left]
    rw [b,Matrix.smul_apply,Matrix.smul_apply,Matrix.one_apply_eq,Matrix.one_apply_eq]
  rw [he i hi]

end Sites.Toral

end Holant.Pauli

