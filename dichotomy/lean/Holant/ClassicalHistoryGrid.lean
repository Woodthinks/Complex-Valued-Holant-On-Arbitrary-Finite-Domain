import Holant.ClassicalHistoryChange
import Holant.ClassicalSpreadWindow

/-!
# Pauli registration at all unpaired positions of a grid

Each ordinary exchange is used on the full physical wire. Holding the
local tuple fixed in a controlled family permits the three-window test
without adding a pinning gadget to the original signature set.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli

open Matrix Channel Cook.Directed
open scoped MatrixOrder ComplexOrder Kronecker Classical

namespace History

open Slot Slot.Spread Change

variable {C D X J : Type} [Fintype C] [DecidableEq C] [Fintype D]
  [DecidableEq D] [Nonempty D] {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype X] [DecidableEq X] [Fintype J] {E : J → Op X}
  {P : Placement C D X} (h : History S) (H : Physical S)
  (L : Grid E) (a : J) (he : Conditional.Sectors E) (hp : h.Has P (E a))
  (hg : ∀ s, (P.pair P).Allows S (L.gate s))
  {f : Config (L.T a) → ℂ} (hr : Ready f)
  (hf : h.Has P (expand (L.V a) (vecMulVec f (star f)))) {j : L.I}

include H he hp hg hf in
theorem on_window (W : Window hr j) : h.Registered P (Slot.chart (L.V a) j) := by
  have ht := triple_gate H (h.constant H (hg {j})) (h.constant H (hg W.s))
    (h.constant H (hg {W.i})) hp hf
  rw [triple_lift L he a,chart_transfer W] at ht
  have hn : (Fintype.card ((L.T a j × Slice (L.T a) W.s) × L.T a W.i) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hs := ht.smul (Fintype.card ((L.T a j × Slice (L.T a) W.s) × L.T a W.i) : ℂ)⁻¹
  rw [inv_smul_smul₀ hn] at hs
  exact at_change H (Slot.chart_iso (L.iso a) j) (right_iso (L.iso a) W.s)
    (Slot.chart_iso (L.iso a) W.i) hs (reduced_psd f W.three) (hr.full j) W.full
    (reduced_trace f _ hr.normalized) W.old_product W.neighbour_product W.dependent

include H he hp hg hf in
theorem unpaired (hd : 1 < hr.ranks.dim j) (hn : ∀ i, i ≠ j → hr.ranks.rank {i,j} ≠ 1) :
    h.Registered P (Slot.chart (L.V a) j) := by
  obtain ⟨W⟩ := hr.window j hd hn
  exact h.on_window H L a he hp hg hr hf W

end History

end Holant.Pauli

