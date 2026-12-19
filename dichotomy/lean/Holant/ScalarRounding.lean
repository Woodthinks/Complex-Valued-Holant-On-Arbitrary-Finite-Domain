import Holant.ChannelDiscrete
import Holant.Coordinates

/-! An integer sheet count preserving all homogeneous relations. The
same rational functional treats the normalization and every label. -/
set_option autoImplicit false
noncomputable section
namespace Holant.PhaseFlow
open Finset
open scoped Classical

variable {X : Type} [Fintype X]

theorem counts {p : X → ℝ} (hp : ∀ i, 0 < p i) :
    ∃ (n : X → ℕ) (d : ℕ) (L : ℝ →+ ℚ),
      (∀ i, 0 < n i) ∧ 0 < d ∧ (∀ i, L (p i) = n i) ∧ L 1 = d := by
  let a : Option X → ℝ := (Option.elim · 1 p)
  have ha (i) : 0 < a i := by cases i with
    | none => exact one_pos
    | some x => exact hp x
  obtain ⟨f,hf⟩ := Channel.Mixing.rational_positive a
  obtain ⟨b,hb,c,hc⟩ := Coordinates.clear_rationals (f ∘ a)
  let L : ℝ →+ ℚ := |b| • f.toAddMonoidHom
  have hl (i) : L (a i) = (c i).natAbs := by
    change |b| • f (a i) = _
    rw [zsmul_eq_mul,Int.cast_abs,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,hc,Function.comp_apply,
      abs_mul,abs_of_pos (hf i (ha i))]
  have hn (i) : 0 < (c i).natAbs := by
    apply Int.natAbs_pos.mpr
    intro e
    have h := hc i
    rw [e,Int.cast_zero] at h
    exact (mul_ne_zero (Int.cast_ne_zero.mpr hb) (hf i (ha i)).ne') h.symm
  exact ⟨fun i => (c (some i)).natAbs,(c none).natAbs,L,fun i => hn _,hn _,fun i => hl (some i),hl none⟩

end Holant.PhaseFlow
