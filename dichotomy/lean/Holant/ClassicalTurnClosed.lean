import Holant.ClassicalLiftSimple

/-!
# Corrected networks as uniformly flat slot systems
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



structure Flat (W : N.Selection) (f : ∀ v, Config (Local I (fun _ => D) v) → ℂ) : Prop where
  available : ∀ v, Available (N.P v) S (f v)
  ready : W.CompleteAt f
  flat : ∀ v a, W.ketAt f v a ≠ 0 → Change.FlatSlots (W.ketAt f v a)

variable (h : W.CompleteAt (filteredAt r w)) (t : ∀ v, Directions (r.localDirections v))

include F H hw hz h in
theorem flat_corrected :
    W.Flat (r.updated (fun v => r.adjust (w v) (z v)) t) := by
  let q := fun v => r.adjust (w v) (z v)
  have hg (v : V) : Available (N.P v) S (r.updated q t v) :=
    (r.phased_available (q v) (t v) H).source
  refine ⟨hg,h.on_tori F w q t H,?_⟩
  intro v a ha
  rintro ⟨i,j⟩
  have hn : W.ketAt (corrected r w z) v a ≠ 0 :=
    mt ((filter_change F a (q v) H).symmetric.trans (shifted_change F a (q v) (t v) H)).zero ha
  obtain ⟨b,_,he⟩ := corrected_block a H hw hz h i hn
  have hs (u : I v) : SupportOf (reduced (r.updated q t v)
      (Change.Bundle.one (fun _ : I v => D) u)) (N.active ⟨v,u⟩) := by
    rw [Toral.updated,r.rotatedInput_rho (q v) _ H]
    exact r.expanded_support (q v) u
  refine Slot.Array.Saturated.axis (W.grids v) a i j (K := fun i => N.active ⟨v,i⟩)
    H (hg v) (fun i => (W.item ⟨v,i⟩).panel) hs (hw.rotated F H t q v i)
    ha (M := fun i => 1) (z := b) (fun i => Matrix.PosDef.one) ?_
  rw [Toral.updated,r.rotatedInput_rho (q v) _ H,kron_one]
  exact he

variable {f : ∀ v, Config (Local I (fun _ => D) v) → ℂ}

omit [DecidableEq D] in
theorem Flat.proportional (u : W.Flat f) {c : ℂ} (e : Change.Ready (c • W.ketAt f v a))
    {i j : W.Positions v} (b : e.Bond i j) (Q : Change.Paired (c • W.ketAt f v a) i j) :
    Slot.Toral.Proportional Q.W := by
  have hc : c ≠ 0 := fun he => ready_live e (by rw [he,zero_smul])
  have ha : W.ketAt f v a ≠ 0 := fun he => ready_live e (by rw [he,smul_zero])
  exact ((u.flat v a ha).scaled hc).factor e b Q

omit [DecidableEq D] in
theorem Flat.passage (u : W.Flat f) {x y : W.Point} {M : Matrix (SpaceAt x) (SpaceAt y) ℂ}
    (p : W.Passage f x y M) : Slot.Toral.Proportional M := by
  cases p with
  | forward t z => exact (opposite_unit (W.dual t) z).1
  | backward t z => exact (opposite_unit (W.dual t) z).2
  | pair v a c g i j e Q => exact u.proportional a g e Q

end Sites.Selection

end Holant.Pauli

