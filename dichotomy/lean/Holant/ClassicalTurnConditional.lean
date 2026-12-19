import Holant.ClassicalTurnRecurrent
import Holant.ClassicalTurnBranch
import Holant.ClassicalTurnUniform

/-!
# Conditional uniformity of corrected incidence densities

Quarter-power correction fixes the shape of each on-label marginal.
Subsequent independent phase changes preserve every ordinary marginal,
so saturation gives the same shape for all rotated branches.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace Holant.Pauli
namespace Sites.Selection

open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Replay
open Channel.Filtration.Local
open scoped MatrixOrder ComplexOrder Classical

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} {v : V} (F : W.Diagonal r) (a : W.LabelsAt v)
  {A : Audience α D} {R : (Σ v, I v) → Placement α D D}
  {w z : ∀ v, Directions (r.localDirections v)}
  (H : Physical S) (hw : W.FullAt (filteredAt r w))
  (hz : ∀ v, r.Corrects (w v) (z v))


variable (h : W.CompleteAt (filteredAt r w)) (t : ∀ v, Directions (r.localDirections v))

include F H hw in
theorem FullAt.rotated (q : ∀ v, Directions (r.localDirections v)) :
    W.FullAt (r.updated q t) := by
  intro v i
  exact Slot.Array.Saturated.change (W.grids v) i (hw v i) fun a =>
    (filter_change F a (w v) H).symmetric.trans (shifted_change F a (q v) (t v) H)

include H hw hz h in
theorem corrected_block (i : I v) (ha : W.ketAt (corrected r w z) v a ≠ 0) :
    let V := (W.grids v i).V (a i)
    ∃ b : ℂ, 0 < b ∧ Vᴴ * reduced (corrected r w z v)
      (Change.Bundle.one (fun _ : I v => D) i) * V = b • 1 := by
  have hc : W.FullAt (corrected r w z) := fun v i =>
    Slot.Array.Saturated.change (W.grids v) i (hw v i) fun a => full_change a H hw hz
  obtain ⟨c,hn,hr⟩ := hw.corrected_ready H hz h v
  have hg := (r.output_available H (r.adjust (w v) (z v))).source
  exact Slot.Array.Saturated.scalar_input (W.grids v) a i (K := fun i => N.active ⟨v,i⟩)
    H hg (fun i => (W.item ⟨v,i⟩).panel) (r.expanded_support (r.adjust (w v) (z v)))
    (hc v i) ha (fun j => (W.item ⟨v,i⟩).gates {j}) (hn a)
    (fun j => slot_scalar a H hw hz h (hr a ha) ⟨i,j⟩)

include F H hw hz h in
theorem conditional_uniform (i : I v)
    (ha : W.ketAt (r.updated (fun v => r.adjust (w v) (z v)) t) v a ≠ 0) :
    ∃ b : ℂ, 0 < b ∧ reduced (Conditional.project (W.E v)
      (r.updated (fun v => r.adjust (w v) (z v)) t v) a)
      (Change.Bundle.one (fun _ : I v => D) i) = b • W.E v i (a i) := by
  let q := fun v => r.adjust (w v) (z v)
  have hn : W.ketAt (corrected r w z) v a ≠ 0 := by
    exact mt ((filter_change F a (q v) H).symmetric.trans (shifted_change F a (q v) (t v) H)).zero ha
  obtain ⟨b,hb,he⟩ := corrected_block a H hw hz h i hn
  have hg : Available (N.P v) S (r.updated q t v) := (r.phased_available (q v) (t v) H).source
  have hs (u : I v) : SupportOf (reduced (r.updated q t v)
      (Change.Bundle.one (fun _ : I v => D) u)) (N.active ⟨v,u⟩) := by
    rw [Toral.updated,r.rotatedInput_rho (q v) _ H]
    exact r.expanded_support (q v) u
  refine Slot.Array.Saturated.scalar_output (W.grids v) a i
    (K := fun i => N.active ⟨v,i⟩) H hg (fun i => (W.item ⟨v,i⟩).panel) hs
    (hw.rotated F H t q v i) ha hb ?_
  rw [Toral.updated,r.rotatedInput_rho (q v) _ H]
  exact he

end Sites.Selection

end Holant.Pauli

