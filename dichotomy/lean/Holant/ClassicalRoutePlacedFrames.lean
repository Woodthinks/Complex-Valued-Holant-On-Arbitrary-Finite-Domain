import Holant.ClassicalRouteOppositeMarks

/-! Extend selected slot frames to opposite physical frames while
retaining all marked calibrations and all toral weight spaces. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section

namespace Holant.Pauli.Sites.Selection

open Matrix Holant.Channel Holant.Cook.Directed Gauge
open scoped Classical

variable {C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v,Fintype (I v)] [∀ v,DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral} {W : N.Selection} {A : W.Diagonal r}

abbrev readsPoint (A : W.Diagonal r) (x : W.Point) (R : Rot (SpaceAt x)) : Prop :=
  ∀ i j, ((coordinates A x).valᴴ * R.valᴴ) i j ≠ 0 → tag A x i = tag A x j

omit [DecidableEq D] in
theorem absolute_reads {A : W.Diagonal r} {x : W.Point} {R : Rot (SpaceAt x)}
    (h : FiniteForm.Preserves (tag A x) R.val) : readsPoint A x (R * (coordinates A x)⁻¹) := by
  intro i j he
  change ((coordinates A x).valᴴ * (R.val * (coordinates A x).valᴴ)ᴴ) i j ≠ 0 at he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,rot_left,Matrix.one_mul,
    Matrix.conjTranspose_apply] at he
  by_contra e
  exact (star_ne_zero.mp he) (h j i (fun h => e h.symm))

omit [DecidableEq D] in
theorem extend_calibrated_frames (B : W.Slots) (ha : W.Dual r A)
    {M : FiniteForm.Menu} (K : W.Charts M) (hK : W.Coherent K)
    (keep : W.Point → Prop) (hk : ∀ x, keep (W.peer x) ↔ ¬ keep x)
    (hB : ∀ x, keep x → readsPoint A x (chosen B x))
    (hm : ∀ x (h : W.witnessed x), keep x → chosen B x = (K x.1).U x.2.1 x.2.2 h) :
    ∃ F : W.Slots, W.Reads A F ∧ W.Opposite F ∧
      (∀ x (h : W.witnessed x), chosen F x = (K x.1).U x.2.1 x.2.2 h) ∧
      (∀ x, keep x → chosen F x = chosen B x) := by
  obtain ⟨F,ho,hF⟩ := choose_opposite_slots B keep hk
  have hRead (x : W.Point) : readsPoint A x (chosen F x) := by
    by_cases hx : keep x
    · rw [hF x hx]; exact hB x hx
    obtain ⟨U,g⟩ := to_peer x
    have hy := (hk x).mpr hx
    have h : readsPoint A (W.peer x) (chosen F (W.peer x)) := by
      rw [hF _ hy]
      exact hB (W.peer x) hy
    exact (g.adapted ha ho).mpr h
  refine ⟨F,fun p j i => hRead ⟨p,j,i⟩,ho,fun x hx => ?_,hF⟩
  by_cases ht : keep x
  · exact (hF x ht).trans (hm x hx ht)
  obtain ⟨U,g⟩ := to_peer x
  let C := calibratedSlots A K
  have hc : W.Opposite C := calibratedSlots_opposite A K ha hK
  have hy := (hk x).mpr ht
  have hmy := g.witnessed.mp hx
  have ec : chosen F (W.peer x) = chosen C (W.peer x) :=
    ((hF _ hy).trans (hm _ hmy hy)).trans (calibratedSlots_marked A K _ hmy).symm
  exact (g.reverse.frame_unique ho hc ec).trans (calibratedSlots_marked A K _ hx)

end Holant.Pauli.Sites.Selection
