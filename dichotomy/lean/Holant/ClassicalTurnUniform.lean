import Holant.ClassicalScanPhase
import Holant.MachineFuseSmall

/-!
# Scalar marginals after the positive correction

Every slot either has an intrinsic Pauli test in its current history
or belongs to a pure pair. The test forces a flat normalized density
in the first case. The quarter powers on both endpoints of the pair
give the same conclusion in the second case.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace Holant.Pauli
namespace Slot.Hilbert

open Matrix Channel Change
open scoped Kronecker

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I] {T : I → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {V : Matrix X (Config T) ℂ} (i : I) (f : Config T → ℂ)

theorem seen_one (hv : Vᴴ * V = 1) (M : Op (T i)) :
    trace (expand V (vecMulVec f (star f)) * Slot.action (Slot.chart V i) M) =
      trace (reduced f (Bundle.one T i) * M) := by
  let g := f ∘ (separate T i).symm
  have he : expand (Slot.chart V i) (vecMulVec g (star g)) =
      expand V (vecMulVec f (star f)) := by
    rw [Slot.chart,column_change]
    apply congrArg (expand V)
    ext
    simp [Matrix.vecMulVec_apply,g]
  have hf : left (vecMulVec g (star g)) = reduced f (Bundle.one T i) := by
    ext x y
    rw [reduced_entry f (Bundle.one T i) (Bundle.view T {i}ᶜ) rfl]
    rfl
  rw [← he,action_apply,expand_mul (chart_iso hv i),expand_trace (chart_iso hv i),tested_left,hf]


open Cook.Directed

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)} [DecidableEq X] {h : History S}
  {P : Placement C D X}

theorem corner (H : Physical S) (hv : Vᴴ * V = 1) (hf : Ready f)
    (hh : h.Has P (Channel.expand V (vecMulVec f (star f))))
    (hr : h.Registered P (Slot.chart V i)) :
    reduced f (Change.Bundle.one T i) =
      (Fintype.card (T i) : ℂ)⁻¹ • (1 : Op (T i)) := by
  obtain ⟨n,add,M,_,ht⟩ := hr
  exact M.flat (hf.full i) (reduced_trace _ _ hf.normalized)
    (History.shifted H M (Slot.chart_iso hv i) ((History.copied_iff _ M).mp ht)
      hh _ (seen_one i f hv))

end Slot.Hilbert



namespace Sites.Selection
open Matrix Channel Gauge Cook.Directed Conditional Slot Change Assembly Replay
open Channel.Filtration.Local
open scoped MatrixOrder ComplexOrder Classical

variable {α C D V : Type} [Fintype C] [DecidableEq C] [Fintype D] [Nonempty D] [DecidableEq D]
  {G : Cook.Directed.Bundle C} {S : Set (Gate G D)}
  [Fintype V] {I : V → Type} [∀ v, Fintype (I v)] [∀ v, DecidableEq (I v)]
  {N : Sites S I (fun _ => D)} {r : N.Toral}
  {W : N.Selection} {v : V} (a : W.LabelsAt v)
  {A : Audience α D} {R : (Σ v, I v) → Placement α D D}
  {w z : ∀ v, Directions (r.localDirections v)}
  (H : Physical S) (hw : W.FullAt (filteredAt r w))
  (hz : ∀ v, r.Corrects (w v) (z v))


include H in
theorem free_flat {g : ∀ v, Config (Local I (fun _ => D) v) → ℂ}
    (hf : Available (N.P v) S (g v)) {c : ℂ} (hr : Ready (c • W.ketAt g v a))
    (j : W.Positions v) (hj : hr.Free j) :
    reduced (c • W.ketAt g v a) (Change.Bundle.one (W.Row v a) j) =
      (Fintype.card (W.Row v a j) : ℂ)⁻¹ • (1 : Op (W.Row v a j)) := by
  have hv : (W.localChart v a)ᴴ * W.localChart v a = 1 := (Slot.Array.grid (W.grids v)).iso a
  exact Slot.Hilbert.corner (V := W.localChart v a) (P := arena (N.P v)) (h := W.history H v a)
    (T := W.Row v a) j _ H hv hr (W.ketAt_available (f := g) H v a hf c)
    (W.all_free (f := g) H v a hf hr j hj)

variable (h : W.CompleteAt (filteredAt r w))

include H hw hz h in
theorem slot_scalar {c : ℂ} (hr : Ready (c • W.ketAt (corrected r w z) v a))
    (i : W.Positions v) :
    ∃ b : ℂ, 0 < b ∧ reduced (c • W.ketAt (corrected r w z) v a)
      (Change.Bundle.one (W.Row v a) i) = b • (1 : Op (W.Row v a i)) := by
  by_cases hi : hr.Free i
  · exact ⟨(Fintype.card (W.Row v a i) : ℂ)⁻¹,inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos),
      free_flat (g := corrected r w z) a H (r.output_available H (r.adjust (w v) (z v))).source hr i hi⟩
  obtain ⟨j,hj⟩ := not_forall_not.mp hi
  obtain ⟨Q⟩ := hj.extract
  obtain ⟨d,hd,he,_⟩ := full_pair a H hw hz h hr hj Q
  exact ⟨_,mul_pos Q.positive hd,by rw [Q.first_image,he,smul_smul]⟩

end Sites.Selection

end Holant.Pauli

